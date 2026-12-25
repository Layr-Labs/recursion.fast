import PackedBundle0185
import PackedBundle0187
import PackedBundle0063Part1
import PackedBundle0178Part1
import LvmKeccakCallerTape
import PackedBundle0156Part1
import PackedBundle0136Part1
import Lvm6VMulB
import Lvm6StmtPhase
import Lvm6VTw
import LvmFrontMech
import LvmBits

section BroadPackedBundle0191
section ScopeLvm6KProg
-- New for lvm6 K1: the tree batch's and the sponge batch's Keccak programs on the v6 transcript
-- (`FORMAT6.md` §4, §6.2 rows 1–10, §6.3), in season 1's DSL at `E2`. Frozen with `Lvm6KStmt`
-- (`docs/lvm6/stages/K1-keccak.md`).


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

/-- **Rows 6–8** for the zero-midstate `16:1` RMFE tree (`D = 24, S = 1`): `G(3) D(4)` → `r_lane`,
the packed first claim, 24 `Shape.tape` RMFE layers, no middle-state opening. -/
def kHead6 (κ : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layers6 κ (List.range 24) (firstClaimT inst lanes output) >>= fun claim ↦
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

end ScopeLvm6KProg

section ScopeLvmQEqKeccakAlgG
-- New for lvm2 E2F (E2F-QH4): the Keccak GKR verifier's weight algebra (`LvmQEqKeccakAlg`…`Alg4`) over a field
-- parameter `F`, on `V`'s generic definitions (`LvmE2VBase`, `LvmE2VProg`), for the circuit at `E2` and `E3`.



/-!
# The Keccak weight algebra over a field

The circuit never writes a claim's `1600` position weights: it keeps the slice challenges `a` and the lane
weights `B` of the product weights `w(64ℓ + z) = eq(a, z)·B(ℓ)` and evaluates `Lᵀ(w)` (`linearTransposeF`)
through the guest's structured forms (`LvmQKeccakSpec`). Here the forms and their equalities with `V`'s
materialised weights hold over any field `F` (the `E3` statements of `LvmQEqKeccakAlg*` are their instances at
`FE`, the `E2` circuit's at `FE2`):

* forms: `eqAtG`, `prodWG`, `rotSumG`, `laneFormF` (**`lt_posF`**: entry `j` of `Lᵀ(prodW A B)` is a lane form),
  `weightedFG`, `lowTabG`/`highTabG`/`shiftLHG`, `flipFormG`,
  `rcBitG`, `iotaFG`, `firstWG` (`lanes ⊗ g^z`), `indexProdG`;
* **`lane_dotG`**: `Σ_z u(z)·Lᵀ(prodW A B)(64ℓ + z) = laneForm B (rotSum u A) ℓ`;
* `eqAtG_prod`, `eqAtG_split`, **`shift_LHG`** (the rotated `eq` sum through two 8-entry tables);
* **`iota_flipsG`**, **`iota_firstG`** (round constants use bits `2^i − 1`);
* **`weighted_firstG`** (`Σ_ℓ f(ℓ)·lanes(ℓ)·indexProd b`);
* the openings' fold (`slotWeightsF`, `foldRowsF`): **`open_committedG`**, **`open_inputG`**,
  `open_input_ltG`, `open_committed_firstG`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.E2V Finset

/-! ## Constants -/

theorem keccakPi_ltG {i : ℕ} (hi : i < 25) : keccakPi i < 25 := by
  unfold keccakPi; (clear * - i hi; omega)

theorem iotaPos_ltG {i : ℕ} (hi : i < 7) : iotaPos i < 64 := by
  unfold iotaPos
  interval_cases i <;> decide

/-- Round constants use the bits `2^i − 1` only (a submask of `Σ_i 2^(2^i − 1)`). -/
theorem rc_bitsG : ∀ rc ∈ keccakRC, ∀ z < 64, rc.toNat.testBit z = true →
    z ∈ (List.range 7).map iotaPos := by
  have hA : ∀ z < 64, (9223372039002292363 : Nat).testBit z = true → z ∈ (List.range 7).map iotaPos := by
    decide
  have hall : (keccakRC.all fun rc => rc.toNat &&& 9223372039002292363 == rc.toNat) = true := by decide
  intro rc hrc z hz ht
  have h1 := List.all_eq_true.mp hall rc hrc
  rw [beq_iff_eq] at h1
  apply hA z hz
  rw [← h1, Nat.testBit_land] at ht
  exact ((Bool.and_eq_true _ _).mp ht).2

section

variable {F : Type} [Field F]

/-! ## The forms -/

/-- `eq(a, z)`: entry `z` of `eqKernelF a`. -/
def eqAtG (a : List F) (z : ℕ) : F := (eqKernelF a).getD z 0

/-- The product weights `w(64ℓ + z) = A(z)·B(ℓ)`. -/
def prodWG (A : ℕ → F) (B : List F) : List F :=
  (List.range keccakBits).map fun j => A (j % 64) * B.getD (j / 64) 0

/-- `Σ_{z<64} u(z)·A((z + s) mod 64)`. -/
def rotSumG (u A : ℕ → F) (s : ℕ) : F := sumF ((List.range 64).map fun z => u z * A ((z + s) % 64))

/-- **Lane `ℓ`'s form** from `R = rotSum u A` (`laneForm`). -/
def laneFormF (B : List F) (R : ℕ → F) (l : ℕ) : F :=
  B.getD (keccakPi l) 0 * R (rho l) +
  sumF ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 1) % 5 + 5 * y)) 0 * R (rho ((l % 5 + 1) % 5 + 5 * y))) +
  sumF ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 4) % 5 + 5 * y)) 0 * R ((rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64))

/-- `Σ_{ℓ<25} f(ℓ) Σ_{z<64} e(z)·W(64ℓ + z)`. -/
def weightedFG (f e W : List F) : F :=
  sumF ((List.range 25).map fun l => f.getD l 0 * sumF ((List.range 64).map fun z => e.getD z 0 * W.getD (64 * l + z) 0))

/-- `L_c(r_l)` (`lowTab`). -/
def lowTabG (a b : List F) (c rl : ℕ) : F :=
  sumF ((List.range 8).map fun z =>
    if (z + rl) / 8 = c then eqAtG (b.take 3) z * eqAtG (a.take 3) ((z + rl) % 8) else 0)

/-- `H(k)` (`highTab`). -/
def highTabG (a b : List F) (k : ℕ) : F :=
  sumF ((List.range 8).map fun z => eqAtG (b.drop 3) z * eqAtG (a.drop 3) ((z + k) % 8))

/-- `shift(r)` from the tables (`shiftLH`). -/
def shiftLHG (a b : List F) (r : ℕ) : F :=
  lowTabG a b 0 (r % 8) * highTabG a b (r / 8) + lowTabG a b 1 (r % 8) * highTabG a b ((r / 8 + 1) % 8)

/-- `flip_i`, the weight of slice `2^i − 1` of lane `0` as a lane form (`flipForm`). -/
def flipFormG (B : List F) (A : ℕ → F) (i : ℕ) : F :=
  laneFormF B (fun s => A ((iotaPos i + s) % 64)) 0

/-- Bit `2^i − 1` of a round constant (`rcBit`). -/
def rcBitG (rc : UInt64) (i : ℕ) : F := if rc.toNat.testBit (iotaPos i) then 1 else 0

/-- The iota sum on weights `W`: `Σ_{z ∈ bits(rc)} W(z)` (`iotaF`). -/
def iotaFG (rc : UInt64) (W : List F) : F :=
  sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (W.getD z 0) else none)

/-- The first claim's weights: lane `ℓ`'s weight times `g^z` (`firstW` at `g = x`). -/
def firstWG (g : F) (lanes : List F) : List F :=
  (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * g ^ (j % 64)

/-- `Π_t (1 + b_t·(1 + g^(2^t)))` (`indexMle` at `g = x`). -/
def indexProdG (g : F) (b : List F) : F := ∏ t ∈ range b.length, (1 + b.getD t 0 * (1 + g ^ (2 ^ t)))

/-! ## Product weights through the transpose: `lane_dotG` -/

theorem prodWG_getD (A : ℕ → F) (B : List F) {j : ℕ} (hj : j < 1600) :
    (prodWG A B).getD j 0 = A (j % 64) * B.getD (j / 64) 0 := by
  simp [prodWG, keccakBits, List.getD_eq_getElem?_getD, hj]

theorem prodWG_length (A : ℕ → F) (B : List F) : (prodWG A B).length = 1600 := by
  simp [prodWG, keccakBits]

theorem gOf_prodWG (A : ℕ → F) (B : List F) {p : ℕ} (hp : p < 1600) :
    gOfF (prodWG A B) p = A ((p % 64 + rho (p / 64)) % 64) * B.getD (keccakPi (p / 64)) 0 := by
  have hpi := keccakPi_ltG (i := p / 64) (by (clear * - p hp; omega))
  have hd : LeanVM.Protocol.KeccakGkr.rhoPiDst p =
      64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64 := by
    unfold LeanVM.Protocol.KeccakGkr.rhoPiDst; rw [keccakPi_eqV, keccakRho_eqV]
  rw [gOfF, hd, prodWG_getD A B (by (clear * - p hpi hd; omega))]
  have e1 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) % 64 =
      (p % 64 + keccakRho.getD (p / 64) 0) % 64 := by (clear * - p hd; omega)
  have e2 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) / 64 =
      keccakPi (p / 64) := by (clear * - p e1; omega)
  rw [e1, e2]
  rfl

theorem col_dotG (A u : ℕ → F) (B : List F) {x : ℕ} (hx : x < 5) (c : ℕ) :
    ∑ z ∈ range 64, u z * colLF (gOfF (prodWG A B)) x ((z + c) % 64) =
      ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + c) % 64 + rho (x + 5 * y)) % 64) := by
  simp only [colLF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_range] at hy hz
  rw [gOf_prodWG A B (by (clear * - x y z c hx hy; omega))]
  have e1 : (64 * (x + 5 * y) + (z + c) % 64) % 64 = (z + c) % 64 := by (clear * - x y z c; omega)
  have e2 : (64 * (x + 5 * y) + (z + c) % 64) / 64 = x + 5 * y := by (clear * - x y z c e1; omega)
  rw [e1, e2]
  ring

/-- **A lane of the transposed product weights against a slice vector `u`.** -/
theorem lane_dotG (A u : ℕ → F) (B : List F) {l : ℕ} (hl : l < 25) :
    sumF ((List.range 64).map fun z => u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0) =
      laneFormF B (rotSumG u A) l := by
  rw [sumF_map_range]
  have hz : ∀ z ∈ range 64, u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0 =
      u z * gOfF (prodWG A B) (64 * l + z) +
        u z * colLF (gOfF (prodWG A B)) ((l % 5 + 1) % 5) ((z + 0) % 64) +
        u z * colLF (gOfF (prodWG A B)) ((l % 5 + 4) % 5) ((z + 1) % 64) := by
    intro z hz
    simp only [Finset.mem_range] at hz
    rw [linearTransposeF_getD _ (by (clear * - l z hl hz; omega)), thetaTF]
    have e1 : (64 * l + z) / 64 % 5 = l % 5 := by (clear * - l z hz; omega)
    have e2 : (64 * l + z) % 64 = z := by (clear * - l z hz e1; omega)
    have e3 : (z + 0) % 64 = z := by (clear * - z l e1 e2; omega)
    rw [e1, e2, e3, mul_add, mul_add]
  rw [Finset.sum_congr rfl hz, Finset.sum_add_distrib, Finset.sum_add_distrib,
    col_dotG A u B (by (clear * - l; omega)), col_dotG A u B (by (clear * - l; omega))]
  have h1 : ∑ z ∈ range 64, u z * gOfF (prodWG A B) (64 * l + z) =
      B.getD (keccakPi l) 0 * rotSumG u A (rho l) := by
    rw [rotSumG, sumF_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hz
    rw [gOf_prodWG A B (by (clear * - l z hl hz; omega))]
    have e1 : (64 * l + z) % 64 = z := by (clear * - l z hz; omega)
    have e2 : (64 * l + z) / 64 = l := by (clear * - l z e1; omega)
    rw [e1, e2]
    ring
  have h2 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 0) % 64 + rho (x + 5 * y)) % 64) =
      sumF ((List.range 5).map fun y => B.getD (keccakPi (x + 5 * y)) 0 * rotSumG u A (rho (x + 5 * y))) := by
    intro x
    rw [sumF_map_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSumG, sumF_map_range]
    simp only [Nat.add_zero, Nat.mod_add_mod]
  have h3 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 1) % 64 + rho (x + 5 * y)) % 64) =
      sumF ((List.range 5).map fun y =>
        B.getD (keccakPi (x + 5 * y)) 0 * rotSumG u A ((rho (x + 5 * y) + 1) % 64)) := by
    intro x
    rw [sumF_map_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSumG, sumF_map_range]
    rw [Finset.sum_congr rfl (fun z _ => by
      rw [show ((z + 1) % 64 + rho (x + 5 * y)) % 64 = (z + (rho (x + 5 * y) + 1) % 64) % 64 by (clear * - z x y l; omega)])]
  rw [h1, h2, h3]
  rfl

/-- **Entry `j` of the transposed product weights** is a lane form at slice `j mod 64` (`lt_pos` over `F`). -/
theorem lt_posF (A : ℕ → F) (B : List F) {j : ℕ} (hj : j < 1600) :
    (linearTransposeF (prodWG A B)).getD j 0 = laneFormF B (fun s => A ((j % 64 + s) % 64)) (j / 64) := by
  have h := lane_dotG A (fun z => if z = j % 64 then 1 else 0) B (l := j / 64) (by (clear * - j hj; omega))
  rw [sumF_map_range] at h
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    show j % 64 < 64 from Nat.mod_lt _ (by (clear * - j; omega)), if_true] at h
  rw [show 64 * (j / 64) + j % 64 = j by (clear * - j; omega)] at h
  rw [h]
  congr 1
  funext s
  unfold rotSumG
  rw [sumF_map_range]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    show j % 64 < 64 from Nat.mod_lt _ (by (clear * - j; omega)), if_true]

/-! ## `eqKernelF` entries: the product formula, the split, the rotated sum -/

theorem getD_map_mulG (l : List F) (c : F) (z : ℕ) : (l.map (· * c)).getD z 0 = l.getD z 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[z]? <;> simp

/-- The product formula's factors. -/
def eqProdG (p : List F) (z : ℕ) : F :=
  ∏ t ∈ range p.length, (if z.testBit t then p.getD t 0 else 1 + p.getD t 0)

/-- **`eq(p, z) = Π_t (bit t of z ? p_t : 1 + p_t)`** below `2^|p|`. -/
theorem eqAtG_prod : ∀ (p : List F) {z : ℕ}, z < 2 ^ p.length → eqAtG p z = eqProdG p z := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro z hz; simp at hz; subst hz; simp [eqAtG, eqKernelF, eqProdG]
  | append_singleton p r ih =>
    intro z hz
    have hl := eqKernelF_length p
    rw [List.length_append, List.length_singleton, pow_succ] at hz
    have hget : ∀ t < p.length, (p ++ [r]).getD t 0 = p.getD t 0 := by
      intro t ht; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]
    have hlast : (p ++ [r]).getD p.length 0 = r := by simp [List.getD_eq_getElem?_getD]
    unfold eqProdG
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, hlast]
    rw [Finset.prod_congr rfl (fun t ht => by rw [hget t (Finset.mem_range.mp ht)])]
    unfold eqAtG
    rw [eqKernelF_append]
    by_cases hz' : z < 2 ^ p.length
    · rw [List.getD_append _ _ _ _ (by simp [hl, hz']), getD_map_mulG]
      have := ih hz'
      unfold eqAtG eqProdG at this
      rw [this, Nat.testBit_lt_two_pow hz']
      simp
    · obtain ⟨z', rfl⟩ : ∃ z', z = 2 ^ p.length + z' := ⟨z - 2 ^ p.length, by omega⟩
      have hz'' : z' < 2 ^ p.length := by omega
      rw [List.getD_append_right _ _ _ _ (by simp [hl]), List.length_map, hl,
        show 2 ^ p.length + z' - 2 ^ p.length = z' by omega, getD_map_mulG]
      have := ih hz''
      unfold eqAtG eqProdG at this
      rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz'']
      simp only [Bool.not_false, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)]

/-- **`eq` of a 6-point splits** into its low and high three coordinates. -/
theorem eqAtG_split {a : List F} (ha : a.length = 6) {z : ℕ} (hz : z < 64) :
    eqAtG a z = eqAtG (a.take 3) (z % 8) * eqAtG (a.drop 3) (z / 8) := by
  rw [eqAtG_prod a (by rw [ha]; (clear * - hz; omega)), eqAtG_prod _ (by simp [ha]; (clear * - z F a; omega)),
    eqAtG_prod _ (by simp [ha]; (clear * - z F a hz; omega))]
  unfold eqProdG
  rw [ha, show (6 : ℕ) = 3 + 3 from rfl, Finset.prod_range_add]
  simp only [List.length_take, List.length_drop, ha, show min 3 6 = 3 from rfl,
    show 6 - 3 = 3 from rfl]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hb : (z % 8).testBit t = z.testBit t := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp [ht']
    have hg : (a.take 3).getD t 0 = a.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, ht']
    rw [hb, hg]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hb : (z / 8).testBit t = z.testBit (3 + t) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    have hg : (a.drop 3).getD t 0 = a.getD (3 + t) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hb, hg]

/-- **The rotated `eq` sum through the guest's tables** (`keccak_shifts_eq`). -/
theorem shift_LHG {a b : List F} (ha : a.length = 6) (hb : b.length = 6) {r : ℕ} (hr : r < 64) :
    rotSumG (eqAtG b) (eqAtG a) r = shiftLHG a b r := by
  have hterm : ∀ zh < 8, ∀ zl < 8, eqAtG b (8 * zh + zl) * eqAtG a ((8 * zh + zl + r) % 64) =
      (eqAtG (b.take 3) zl * eqAtG (a.take 3) ((zl + r % 8) % 8)) *
        (eqAtG (b.drop 3) zh * eqAtG (a.drop 3) ((zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8)) := by
    intro zh hzh zl hzl
    rw [eqAtG_split hb (by (clear * - zh zl F a b r hzh hzl; omega)), eqAtG_split ha (by (clear * - zh zl r F a b; omega))]
    have e1 : (8 * zh + zl) % 8 = zl := by (clear * - zh zl F a b r hzl; omega)
    have e2 : (8 * zh + zl) / 8 = zh := by (clear * - zh zl F a b r e1; omega)
    have e3 : (8 * zh + zl + r) % 64 % 8 = (zl + r % 8) % 8 := by (clear * - zh zl r F a b e1; omega)
    have e4 : (8 * zh + zl + r) % 64 / 8 = (zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8 := by (clear * - zh zl r F a b e1 e3; omega)
    rw [e1, e2, e3, e4]
    ring
  unfold rotSumG
  rw [sumF_map_range, show (64 : ℕ) = 8 * 8 from rfl, sum_range_mulB,
    Finset.sum_congr rfl (fun zh hzh => Finset.sum_congr rfl (fun zl hzl =>
      hterm zh (Finset.mem_range.mp hzh) zl (Finset.mem_range.mp hzl))), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold shiftLHG lowTabG highTabG
  simp only [sumF_map_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zl hzl => ?_
  have hzl' := Finset.mem_range.mp hzl
  rcases (show (zl + r % 8) / 8 = 0 ∨ (zl + r % 8) / 8 = 1 by (clear * - zl r F a b hzl'; omega)) with hc | hc
  · rw [hc, if_pos rfl, if_neg (by decide), zero_mul, Nat.add_zero, add_zero,
      Nat.mod_eq_of_lt (show r / 8 < 8 by (clear * - r F a b hr zl; omega))]
  · rw [hc, if_neg (by decide), if_pos rfl, zero_mul, zero_add]

/-! ## The iota term -/

theorem sumF_filterMapG (P : ℕ → Bool) (g : ℕ → F) (n : ℕ) :
    sumF ((List.range n).filterMap fun z => if P z then some (g z) else none) =
      ∑ z ∈ range n, if P z then g z else 0 := by
  rw [sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : P n <;> simp [h]

/-- **The iota sum for a round constant** reads the weights at `2^i − 1` only. -/
theorem iotaF_reduceG {rc : UInt64} (hrc : rc ∈ keccakRC) (W : List F) :
    iotaFG rc W = sumF ((List.range 7).map fun i => rcBitG rc i * W.getD (iotaPos i) 0) := by
  unfold iotaFG
  rw [sumF_filterMapG (fun z => rc.toNat.testBit z) (fun z => W.getD z 0), sumF_map_range]
  have hsub : (range 7).image iotaPos ⊆ range 64 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (iotaPos_ltG (Finset.mem_range.mp hi))
  rw [← Finset.sum_subset hsub (fun z hz hz' => by
    have hz64 := Finset.mem_range.mp hz
    by_cases hb : rc.toNat.testBit z = true
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (rc_bitsG rc hrc z hz64 hb)
      exact hz' (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), rfl⟩)
    · simp [hb])]
  rw [Finset.sum_image (fun i hi j hj hij => by
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    unfold iotaPos at hij
    interval_cases i <;> interval_cases j <;> simp_all)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rcBitG
  by_cases hb : rc.toNat.testBit (iotaPos i) = true <;> simp [hb]

/-- The weight at slice `2^i − 1` of lane `0` of the transposed product weights is `flipFormG`. -/
theorem lt_flipG (A : ℕ → F) (B : List F) {i : ℕ} (hi : i < 7) :
    (linearTransposeF (prodWG A B)).getD (iotaPos i) 0 = flipFormG B A i := by
  have h := lane_dotG A (fun z => if z = iotaPos i then 1 else 0) B (l := 0) (by decide)
  rw [sumF_map_range] at h
  simp only [Nat.mul_zero, Nat.zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, iotaPos_ltG hi, if_true] at h
  rw [h]
  unfold flipFormG
  congr 1
  funext s
  unfold rotSumG
  rw [sumF_map_range]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, iotaPos_ltG hi, if_true]

/-- **The iota term on transposed product weights**, for every round constant. -/
theorem iota_flipsG {rc : UInt64} (hrc : rc ∈ keccakRC) (A : ℕ → F) (B : List F) :
    iotaFG rc (linearTransposeF (prodWG A B)) =
      sumF ((List.range 7).map fun i => rcBitG rc i * flipFormG B A i) := by
  rw [iotaF_reduceG hrc, List.map_congr_left (fun i hi => by rw [lt_flipG A B (List.mem_range.mp hi)])]

/-! ## The first claim: weights `lanes ⊗ g^z` -/

theorem firstWG_getD (g : F) (lanes : List F) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (firstWG g lanes).getD (64 * l + z) 0 = lanes.getD l 0 * g ^ z := by
  have h : 64 * l + z < 1600 := by (clear * - l z hl hz; omega)
  simp only [firstWG, keccakBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range h, Option.map_some, Option.getD_some]
  rw [show (64 * l + z) / 64 = l by (clear * - l z hz; omega), show (64 * l + z) % 64 = z by (clear * - l z hz; omega)]

theorem firstWG_length (g : F) (lanes : List F) : (firstWG g lanes).length = 1600 := by
  simp [firstWG, keccakBits]

/-- `Σ_{z<2^n} eq(β, z)·g^z = Π_t ((1 + β_t) + β_t·g^(2^t))` (product formula). -/
theorem sum_eqProd_powG (β : ℕ → F) (g : F) : ∀ n : ℕ,
    ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z =
      ∏ t ∈ range n, ((1 + β t) + β t * g ^ (2 ^ t))
  | 0 => by simp
  | n + 1 => by
    have h1 : ∑ z ∈ range (2 ^ n), (∏ t ∈ range (n + 1), (if z.testBit t then β t else 1 + β t)) * g ^ z =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z * (1 + β n) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz']
      simp only [Bool.false_eq_true, ite_false]
      ring
    have h2 : ∑ z ∈ range (2 ^ n),
        (∏ t ∈ range (n + 1), (if (2 ^ n + z).testBit t then β t else 1 + β t)) * g ^ (2 ^ n + z) =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z *
          (β n * g ^ (2 ^ n)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz', pow_add]
      simp only [Bool.not_false, ite_true]
      rw [Finset.prod_congr rfl (fun t ht => by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)])]
      ring
    rw [pow_succ, show 2 ^ n * 2 = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add, h1, h2,
      Finset.prod_range_succ, ← sum_eqProd_powG β g n, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_add]

/-- `Σ_z eq(b, z)·g^z = indexProd g b` for a six-point. -/
theorem sum_eq_gen_powG (g : F) {b : List F} (hb : b.length = 6) :
    ∑ z ∈ range 64, eqAtG b z * g ^ z = indexProdG g b := by
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [eqAtG_prod b (by rw [hb]; exact Finset.mem_range.mp hz)])]
  unfold eqProdG indexProdG
  rw [hb, show (64 : ℕ) = 2 ^ 6 from rfl, sum_eqProd_powG (fun t => b.getD t 0) g 6]
  refine Finset.prod_congr rfl fun t _ => by ring

/-- **The first claim's final-check weight**: `(Σ_ℓ f(ℓ)·lanes(ℓ))·indexProd g b`. -/
theorem weighted_firstG (g : F) (f lanes b : List F) (hb : b.length = 6) :
    weightedFG f (eqKernelF b) (firstWG g lanes) =
      sumF ((List.range 25).map fun l => f.getD l 0 * lanes.getD l 0) * indexProdG g b := by
  unfold weightedFG
  rw [sumF_map_range, sumF_map_range, Finset.sum_mul, ← sum_eq_gen_powG g hb]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [sumF_map_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [firstWG_getD g lanes (Finset.mem_range.mp hl) (Finset.mem_range.mp hz)]
  unfold eqAtG
  ring

/-- **The first claim's iota term**, per bit: `Σ_i rcBit_i · lanes(0)·g^(2^i−1)`. -/
theorem iota_firstG (g : F) {rc : UInt64} (hrc : rc ∈ keccakRC) (lanes : List F) :
    iotaFG rc (firstWG g lanes) =
      sumF ((List.range 7).map fun i => rcBitG rc i * (lanes.getD 0 0 * g ^ iotaPos i)) := by
  rw [iotaF_reduceG hrc]
  refine congrArg sumF (List.map_congr_left (fun i hi => ?_))
  have h := firstWG_getD g lanes (l := 0) (by decide) (iotaPos_ltG (List.mem_range.mp hi))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]

/-! ## The openings (`slotWeightsF` folded by `foldRowsF`) -/

/-- The folded slot weights at column `z`. -/
theorem open_fold_getDG (logSteps : ℕ) (claim : KClaim F) (first count : ℕ) (hfc : first + count ≤ 2)
    {slot : List F} (hs : slot.length = 6) {z : ℕ} (hz : z < 64) :
    (foldRowsF slot (slotWeightsF logSteps claim first count)).getD z 0 =
      ∑ o ∈ range 64, eqAtG slot o *
        slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights first count o z := by
  obtain ⟨-, -, h3⟩ := foldAllF_eq slot (slotWeightsF logSteps claim first count)
    (by rw [slotWeightsF_length _ _ _ _ hfc, hs]; rfl)
    (fun o ho => slotWeightsF_row_length _ _ _ _ hfc (by rwa [slotWeightsF_length _ _ _ _ hfc] at ho))
  rw [foldRowsF_eq, h3 z hz, hs, show (2 : ℕ) ^ 6 = 64 from rfl]
  refine Finset.sum_congr rfl fun o ho => ?_
  have ho' := Finset.mem_range.mp ho
  rw [slotWeightsF_getD _ _ _ _ hfc ho', eqAtG, eqKernelF_getD, ite_eq_left (by rw [hs]; exact ho')]

theorem fold_lengthG (logSteps : ℕ) (claim : KClaim F) (first count : ℕ) (hfc : first + count ≤ 2)
    {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim first count)).length = 64 :=
  (foldAllF_eq slot (slotWeightsF logSteps claim first count)
    (by rw [slotWeightsF_length _ _ _ _ hfc, hs]; rfl)
    (fun o ho => slotWeightsF_row_length _ _ _ _ hfc (by rwa [slotWeightsF_length _ _ _ _ hfc] at ho))).2.1

/-- **The committed outputs' opening** (`first = 1`, `count = 1`): column `0` of the fold. -/
theorem open_committedG (logSteps : ℕ) (claim : KClaim F) {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim 1 1)).getD 0 0 =
      sumF ((List.range 25).map fun l => eqAtG slot (25 + l) *
        (eqKernelF (claim.point.drop (logSteps - 4))).getD 0 0 * claim.weights.getD (64 * l) 0) := by
  rw [open_fold_getDG _ _ _ _ (by decide) hs (by decide), sumF_map_range,
    show (64 : ℕ) = 25 + (25 + 14) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ o ∈ range 25, eqAtG slot o *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 1 1 o 0 = 0 :=
    Finset.sum_eq_zero fun o ho => by
      rw [slotWtF, if_neg (by have := Finset.mem_range.mp ho; (clear * - o F slot this; omega)), mul_zero]
  have h2 : ∑ k ∈ range 14, eqAtG slot (25 + (25 + k)) *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 1 1 (25 + (25 + k)) 0 = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [slotWtF, if_neg (by (clear * - k F slot; omega)), mul_zero]
  rw [h0, h2, zero_add, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [slotWtF, if_pos (by (clear * - l F slot hl'; omega)), show (25 + l) / 25 - 1 = 0 by (clear * - l F slot hl'; omega), show (25 + l) % 25 = l by (clear * - l F slot hl'; omega),
    Nat.add_zero, mul_assoc]

theorem dotF_eq_sumG {l r : List F} (hl : l.length = 64) (hr : r.length = 64) :
    dotF l r = ∑ z ∈ range 64, l.getD z 0 * r.getD z 0 := by
  rw [dotF_eq _ _ (by rw [hl, hr]), hl]

/-- **The inputs' opening** (`first = 0`, `count = 2`): the fold against the 64 slices. -/
theorem open_inputG (logSteps : ℕ) (claim : KClaim F) {slot slices : List F} (hs : slot.length = 6)
    (hsl : slices.length = 64) :
    dotF (foldRowsF slot (slotWeightsF logSteps claim 0 2)) slices =
      sumF ((List.range 2).map fun s => sumF ((List.range 25).map fun l =>
        eqAtG slot (25 * s + l) * (eqKernelF (claim.point.drop (logSteps - 4))).getD s 0 *
          sumF ((List.range 64).map fun z => slices.getD z 0 * claim.weights.getD (64 * l + z) 0))) := by
  rw [dotF_eq_sumG (fold_lengthG _ _ _ _ (by decide) hs) hsl]
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [open_fold_getDG _ _ _ _ (by decide) hs (Finset.mem_range.mp hz), Finset.sum_mul]),
    Finset.sum_comm, show (64 : ℕ) = 2 * 25 + 14 from rfl, Finset.sum_range_add]
  have h2 : ∑ k ∈ range 14, ∑ z ∈ range 64, eqAtG slot (2 * 25 + k) *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 0 2 (2 * 25 + k) z *
        slices.getD z 0 = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => by
      rw [slotWtF, if_neg (by (clear * - k z F slot slices; omega)), mul_zero, zero_mul]
  rw [h2, add_zero, sum_range_mulB, sumF_map_range]
  refine Finset.sum_congr rfl fun s hs' => ?_
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hs2 := Finset.mem_range.mp hs'
  have hl' := Finset.mem_range.mp hl
  rw [sumF_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_range.mp hz
  rw [slotWtF, if_pos (by (clear * - s l z F slot slices hs2 hl' hz'; omega)), show (25 * s + l) / 25 - 0 = s by (clear * - s l F slot slices hs2 hl' z; omega),
    show (25 * s + l) % 25 = l by (clear * - s l F slot slices hl' z; omega)]
  ring

/-- The inputs' opening on transposed product weights: lane forms against the slices. -/
theorem open_input_ltG (logSteps : ℕ) (claim : KClaim F) (A : ℕ → F) (B : List F)
    (hw : claim.weights = linearTransposeF (prodWG A B)) {slot slices : List F}
    (hs : slot.length = 6) (hsl : slices.length = 64) :
    dotF (foldRowsF slot (slotWeightsF logSteps claim 0 2)) slices =
      sumF ((List.range 2).map fun s => sumF ((List.range 25).map fun l =>
        eqAtG slot (25 * s + l) * (eqKernelF (claim.point.drop (logSteps - 4))).getD s 0 *
          laneFormF B (rotSumG (fun z => slices.getD z 0) A) l)) := by
  rw [open_inputG logSteps claim hs hsl, hw]
  refine congrArg sumF (List.map_congr_left fun s _ => congrArg sumF (List.map_congr_left fun l hl => ?_))
  rw [lane_dotG A (fun z => slices.getD z 0) B (List.mem_range.mp hl)]

/-- The committed outputs' opening on the first claim's weights (`lanes ⊗ g^z`, slice `0`). -/
theorem open_committed_firstG (g : F) (logSteps : ℕ) (claim : KClaim F) (lanes : List F)
    (hw : claim.weights = firstWG g lanes) {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim 1 1)).getD 0 0 =
      sumF ((List.range 25).map fun l => eqAtG slot (25 + l) *
        (eqKernelF (claim.point.drop (logSteps - 4))).getD 0 0 * lanes.getD l 0) := by
  rw [open_committedG logSteps claim hs, hw]
  refine congrArg sumF (List.map_congr_left fun l hl => ?_)
  have h := firstWG_getD g lanes (List.mem_range.mp hl) (z := 0) (by decide)
  rw [Nat.add_zero] at h
  rw [h, pow_zero, mul_one]

end

end Lvm.Q1

end ScopeLvmQEqKeccakAlgG

section ScopeLvmE2VKS
-- New for lvm2 S1 (E2-F, E2F-V), E2AC-DES §6 statement 7 (`ksSpecE2`, `ksLinkSpecE2`): the `KS` phase (the
-- Keccak reduction with all 25 lanes tied, `12 × 2`) and the `KS` sponge link at `E2`. Kept in its own module:
-- under the 24 h rule KS may stay at `E3` (S2GF `--no-ks`), and then this module leaves the build.






/-!
# `KS` and its link at `E2`

Programs (S2GF phases KS, KSlink; `E3` originals in parentheses):
* `verifyKeccakE2` (`verifyKeccak`): segment and lane coordinates (`c = 1`), the committed segment
  outputs, twelve layers of `Shape.v1`, the outputs' opening (slot rounds `c = 2`, the word), the
  inputs' opening (pack and slot rounds `c = 2`, 64 slices);
* `callerProgE2` (`callerProg`): `h` instance coordinates (`c = 1`), 25 scalars, `verifyKeccakE2`,
  the row switch on the slices;
* `ksLinkProgE2` (`ksLinkProg`): `hk + 5` coordinates `ρ, λ` (`c = 1`), `hk` shift rounds (`c = 2`),
  four scalars, the check.

Statements, at `L₀ = 1` and `εS`:
* **`ksSpecE2`** (7): from doom of `RegionValid`, `OutRel` (all 25 lanes) and `R` to doom of the
  row claim on the `KS` column, the committed outputs' `E2` word claims, the tied lanes' `E2` word
  claims at `r`, and `R`;
* **`ksLinkSpecE2`** (7): from doom of the sponge link and `R` to doom of the four combined claims
  at `ρ'` (`KsClaimsE2`) and `R`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (RegionValid inState laneWord errE)
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.KG (OutRel SpongeLink ksMsg ksSplitN)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The claims at `E2` -/

/-- A column claim on the `KS` column holds (`colTrue`): its multilinear extension at the point. -/
def colTrueE2 (h : ℕ) (col : ℕ → K) (c : ColClaimE2) : Prop :=
  c.column = qkeccak ∧ c.point.length = h + 6 ∧ c.value = stepMleF (h + 6) c.point col

/-- The tied lanes' word claims at `r` (`TiedTrue`). -/
def TiedTrueE2 (h nt : ℕ) (Y : ℕ → ℕ → K) (r v : List E2) : Prop :=
  ∀ l < nt, stepMleF h r (Y l) = v.getD l 0

/-- The claims the `KS` caller leaves (`CallerClaims`). -/
def CallerClaimsE2 (h nt : ℕ) (qk : ℕ → K) (Y : ℕ → ℕ → K) (co : CallerOutE2) : Prop :=
  RowColTrue (h + 6) qk co.2.2.2 ∧ (∀ c ∈ co.2.2.1.1, colTrueE2 h qk c) ∧ TiedTrueE2 h nt Y co.1 co.2.1

/-- **The four combined claims** at `ρ'` (`KsClaims`). -/
def KsClaimsE2 (hk xl : ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam rho' vals : List E2) : Prop :=
  vals.getD 0 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF hk rho' (fun x ↦ Y x l) ∧
  vals.getD 1 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF hk rho' (fun x ↦ ks (x + 2 ^ hk * l)) ∧
  vals.getD 2 0 = ∑ l ∈ range 17, eqAtF lam l *
    ∑ x ∈ range (ksSplitN hk xl), eqAtF rho' x * kF (M x l) ∧
  vals.getD 3 0 = ∑ l ∈ range 17, eqAtF lam l * stepMleF xl (rho'.take xl) (fun x ↦ X x l)

/-! ## The `KS` link's algebra over `F` (`LvmSpongeTableLink`) -/

section KSAlg

variable {F : Type} [Field F] [Algebra K F] [CharP F 2]

omit [Algebra K F] [CharP F 2] in
theorem prodF_eq_prod (l : List F) : prodF l = l.prod := by
  unfold prodF; rw [List.prod_eq_foldl]

omit [Algebra K F] [CharP F 2] in
theorem eqEvalF_nil : eqEvalF ([] : List F) [] = 1 := rfl

omit [Algebra K F] [CharP F 2] in
theorem eqEvalF_cons (a b : F) (x y : List F) :
    eqEvalF (a :: x) (b :: y) = (1 + a + b) * eqEvalF x y := by
  unfold eqEvalF
  rw [List.zipWith_cons_cons, ← List.prod_eq_foldl, ← List.prod_eq_foldl, List.prod_cons]

omit [Algebra K F] [CharP F 2] in
theorem eqAtF_even (r : F) (rs : List F) (w : ℕ) : eqAtF (r :: rs) (2 * w) = (1 + r) * eqAtF rs w := by
  rw [eqAtF_succ, if_neg (by omega), show 2 * w / 2 = w by omega]

omit [Algebra K F] [CharP F 2] in
theorem eqAtF_odd (r : F) (rs : List F) (w : ℕ) : eqAtF (r :: rs) (2 * w + 1) = r * eqAtF rs w := by
  rw [eqAtF_succ, if_pos (by omega), show (2 * w + 1) / 2 = w by omega]

omit [Algebra K F] in
/-- **The equality weights pair to `eqEvalF`** (`sum_eqAt_mul_eqAt`). -/
theorem sum_eqAtF_mul_eqAtF : ∀ (x y : List F), x.length = y.length →
    ∑ w ∈ range (2 ^ x.length), eqAtF x w * eqAtF y w = eqEvalF x y
  | [], [], _ => by simp [eqEvalF]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: x, b :: y, h => by
    simp only [List.length_cons, add_left_inj] at h
    rw [List.length_cons, sum_cube_succW, eqEvalF_cons, ← sum_eqAtF_mul_eqAtF x y h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [eqAtF_even, eqAtF_even, eqAtF_odd, eqAtF_odd]
    linear_combination (a * b * (eqAtF x w * eqAtF y w)) * CharTwo.two_eq_zero (R := F)

/-- The shifted continuation kernel on the cube (`scK`). -/
def scKF (rows : List ℕ) (rho : List F) (k : ℕ) : F := if k + 1 ∈ rows then eqAtF rho (k + 1) else 0

omit [Algebra K F] [CharP F 2] in
/-- **`contShiftF` is the shifted kernel's extension** (`contShiftE_eq`). -/
theorem contShiftF_eq (n : ℕ) {rows : List ℕ} (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ n) (rho rho' : List F) :
    contShiftF rows rho rho' = ∑ k ∈ range (2 ^ n), eqAtF rho' k * scKF rows rho k := by
  classical
  rw [contShiftF, sumF_eq_sum, ← List.sum_toFinset _ hnd]
  simp only [scKF, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i ↦ i - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [show i - 1 + 1 = i by omega]; exact List.mem_toFinset.1 hi⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact List.mem_toFinset.2 hk.2
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    omega
  · intro k _
    simp
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    simp only [show i - 1 + 1 = i by omega]
    ring

variable (hk xl : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam : List F)

/-- The sponge link's zero-test table on `hk + 5` bits at `F` (`ksDelta`): row low, lane high. -/
def ksDeltaF (w : ℕ) : F :=
  if w / 2 ^ hk < 25 then
    kF (ks (w % 2 ^ hk + 2 ^ hk * (w / 2 ^ hk))) +
      (if w % 2 ^ hk ∈ rows then kF (Y (w % 2 ^ hk - 1) (w / 2 ^ hk)) else 0) +
      (if w / 2 ^ hk < 17 then kF (ksMsg (ksSplitN hk xl) M X (w % 2 ^ hk) (w / 2 ^ hk)) else 0)
  else 0

omit [Algebra K F] in
theorem char2_sum3F {a b c : F} (h : a + b + c = 0) : a = b + c := by
  linear_combination h - (b + c) * CharTwo.two_eq_zero (R := F)

/-- A vanishing table is the sponge link (`spongeLink_of_zero`). -/
theorem spongeLink_of_zeroF (hz : ZeroOnF (ksDeltaF (F := F) hk xl rows ks Y M X) [] (hk + 5)) :
    SpongeLink hk rows ks Y (ksMsg (ksSplitN hk xl) M X) := by
  rw [zeroOnF_nil] at hz
  intro i hi l hl
  have := hz (i + 2 ^ hk * l) (by
    have : 2 ^ (hk + 5) = 2 ^ hk * 32 := by rw [pow_add]; rfl
    nlinarith)
  simp only [ksDeltaF, Lvm.KG.idx_div hk hi, Lvm.KG.idx_mod hk hi, if_pos hl] at this
  apply (algebraMap K F).injective
  rw [map_add, apply_ite (algebraMap K F), apply_ite (algebraMap K F), map_zero]
  exact char2_sum3F this

/-- `Y_ω(k)` (`yOm`). -/
def yOmF (k : ℕ) : F := ∑ l ∈ range 25, eqAtF lam l * kF (Y k l)
/-- `in_ω(k)` (`inOm`). -/
def inOmF (k : ℕ) : F := ∑ l ∈ range 25, eqAtF lam l * kF (ks (k + 2 ^ hk * l))
/-- `Msg_ω(k)` (`msgOm`). -/
def msgOmF (k : ℕ) : F := ∑ l ∈ range 17, eqAtF lam l * kF (ksMsg (ksSplitN hk xl) M X k l)

/-- The `KS` link sumcheck's family at `F` (`Fks`). -/
def FksF (rho acc : List F) : F :=
  cubeSumF (fun pt ↦ (∑ k ∈ range (2 ^ hk), eqAtF pt k * scKF rows rho k) *
      (∑ k ∈ range (2 ^ hk), eqAtF pt k * yOmF Y lam k) +
    (∑ k ∈ range (2 ^ hk), eqAtF pt k * eqAtF rho k) *
      (∑ k ∈ range (2 ^ hk), eqAtF pt k * (inOmF hk ks lam k + msgOmF hk xl M X lam k))) hk acc

omit [CharP F 2] in
theorem FksF_plain {β : Type} (kq : β → ℕ → K) (Yq Mq Xq : β → ℕ → ℕ → K) (rho : List F) :
    PlainFamilyF (fun q acc ↦ FksF hk xl rows (kq q) (Yq q) (Mq q) (Xq q) lam rho acc) 2 hk :=
  cube_plainFamilyF _ hk fun _ pre post ↦ PolyLEF.add (polyLEF_mle_mul _ _ _ _ pre post)
    (polyLEF_mle_mul _ _ _ _ pre post)

omit [CharP F 2] in
/-- One row of the table, its lanes combined by `eq(λ, ·)` (`ksDelta_row`). -/
theorem ksDeltaF_row (hl : lam.length = 5) {x : ℕ} (hx : x < 2 ^ hk) :
    ∑ o ∈ range (2 ^ lam.length), eqAtF lam o * ksDeltaF hk xl rows ks Y M X (x + 2 ^ hk * o) =
      inOmF hk ks lam x + (if x ∈ rows then yOmF Y lam (x - 1) else 0) + msgOmF hk xl M X lam x := by
  rw [hl, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have h7 : ∑ o ∈ range 7, eqAtF lam (25 + o) * ksDeltaF hk xl rows ks Y M X (x + 2 ^ hk * (25 + o)) =
      0 := by
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    rw [ksDeltaF, Lvm.KG.idx_div hk hx, if_neg (by omega), mul_zero]
  rw [h7, add_zero]
  have e : ∀ o ∈ range 25, eqAtF lam o * ksDeltaF hk xl rows ks Y M X (x + 2 ^ hk * o) =
      eqAtF lam o * kF (ks (x + 2 ^ hk * o)) +
        ((if x ∈ rows then eqAtF lam o * kF (Y (x - 1) o) else 0) +
          (if o < 17 then eqAtF lam o * kF (ksMsg (ksSplitN hk xl) M X x o) else 0)) := by
    intro o ho
    rw [ksDeltaF, Lvm.KG.idx_div hk hx, Lvm.KG.idx_mod hk hx, if_pos (Finset.mem_range.1 ho),
      mul_add, mul_add, mul_ite, mul_ite, mul_zero, add_assoc]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hY : ∑ o ∈ range 25, (if x ∈ rows then eqAtF lam o * kF (Y (x - 1) o) else 0) =
      if x ∈ rows then yOmF Y lam (x - 1) else 0 := by
    split_ifs <;> simp [yOmF]
  have hM : ∑ o ∈ range 25, (if o < 17 then eqAtF lam o * kF (ksMsg (ksSplitN hk xl) M X x o) else 0) =
      msgOmF hk xl M X lam x := by
    rw [show 25 = 17 + 8 from rfl, Finset.sum_range_add, msgOmF,
      Finset.sum_eq_zero (s := range 8) fun o _ ↦ if_neg (by omega), add_zero]
    exact Finset.sum_congr rfl fun o ho ↦ if_pos (Finset.mem_range.1 ho)
  rw [hY, hM, inOmF, add_assoc]

/-- **The zero test at `(ρ, λ)` is the claim `0`** (`ks_zero_of_claim`). -/
theorem ks_zero_of_claimF (h0 : 0 ∉ rows) (hrows : ∀ i ∈ rows, i < 2 ^ hk) {kchal : List F}
    (hc : kchal.length = hk + 5)
    (H : (0 : F) = FksF hk xl rows ks Y M X (kchal.drop hk) (kchal.take hk) []) :
    ZeroOnF (ksDeltaF hk xl rows ks Y M X) kchal (hk + 5) := by
  have hr : (kchal.take hk).length = hk := by simp [hc]
  have hl : (kchal.drop hk).length = 5 := by simp [hc]
  set ρ := kchal.take hk with hρ
  set lm := kchal.drop hk with hlm
  rw [zeroOnF_full _ hc]
  have hsplit : kchal = ρ ++ lm := (List.take_append_drop hk kchal).symm
  have e1 : ∑ w ∈ range (2 ^ (hk + 5)), eqAtF kchal w * ksDeltaF hk xl rows ks Y M X w =
      ∑ x ∈ range (2 ^ hk), eqAtF ρ x *
        (inOmF hk ks lm x + (if x ∈ rows then yOmF Y lm (x - 1) else 0) + msgOmF hk xl M X lm x) := by
    conv_lhs => rw [hsplit]
    rw [show hk + 5 = hk + lm.length by rw [hl], col_splitF hr]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← ksDeltaF_row hk xl rows ks Y M X lm hl (Finset.mem_range.1 hx), Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  rw [e1]
  refine Eq.trans ?_ H.symm
  rw [FksF, cubeSumF_nil]
  have hcube : ∀ u ∈ range (2 ^ hk),
      (∑ k ∈ range (2 ^ hk), eqAtF (bitsF u hk : List F) k * scKF rows ρ k) *
        (∑ k ∈ range (2 ^ hk), eqAtF (bitsF u hk : List F) k * yOmF Y lm k) +
      (∑ k ∈ range (2 ^ hk), eqAtF (bitsF u hk : List F) k * eqAtF ρ k) *
        (∑ k ∈ range (2 ^ hk), eqAtF (bitsF u hk : List F) k * (inOmF hk ks lm k + msgOmF hk xl M X lm k)) =
      scKF rows ρ u * yOmF Y lm u + eqAtF ρ u * (inOmF hk ks lm u + msgOmF hk xl M X lm u) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu']
  rw [Finset.sum_congr rfl hcube, Finset.sum_add_distrib]
  have hp := Nat.two_pow_pos hk
  obtain ⟨Mk, hMk⟩ : ∃ Mk, 2 ^ hk = Mk + 1 := ⟨2 ^ hk - 1, by omega⟩
  have hshift : ∑ u ∈ range (2 ^ hk), scKF rows ρ u * yOmF Y lm u =
      ∑ x ∈ range (2 ^ hk), eqAtF ρ x * (if x ∈ rows then yOmF Y lm (x - 1) else 0) := by
    rw [hMk, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : Mk + 1 ∉ rows := fun hm ↦ by have := hrows _ hm; omega
    simp only [scKF, hlast, ite_false, zero_mul, add_zero, h0, mul_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hshift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

omit [Algebra K F] [CharP F 2] in
/-- `eq` at the all-ones index of a point is the product of its coordinates (`eqAt_ones`). -/
theorem eqAtF_ones : ∀ pt : List F, eqAtF pt (2 ^ pt.length - 1) = pt.prod
  | [] => by simp
  | r :: rs => by
    have h1 : 1 ≤ 2 ^ rs.length := Nat.one_le_two_pow
    have hm : (2 ^ rs.length * 2 - 1) % 2 = 1 := by omega
    have hd : (2 ^ rs.length * 2 - 1) / 2 = 2 ^ rs.length - 1 := by omega
    rw [eqAtF_succ, List.length_cons, List.prod_cons, pow_succ, hm, hd, eqAtF_ones rs, if_pos rfl]

omit [Algebra K F] [CharP F 2] in
/-- **A row from the split** (`eqAt_split`). -/
theorem eqAtF_split {hk xl : ℕ} (hxl : xl ≤ hk) {pt : List F} (hpt : pt.length = hk) {j : ℕ}
    (hj : j < 2 ^ xl) : eqAtF pt (ksSplitN hk xl + j) = eqAtF (pt.take xl) j * selXF xl pt := by
  have hd : (pt.drop xl).length = hk - xl := by simp [hpt]
  have ht : (pt.take xl).length = xl := by simp [hpt]; omega
  have hp : 2 ^ hk = 2 ^ xl * 2 ^ (hk - xl) := by rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ (hk - xl) := Nat.one_le_two_pow
  have hw : ksSplitN hk xl + j = j + 2 ^ xl * (2 ^ (hk - xl) - 1) := by
    have e := Lvm.KG.ksSplitN_add hxl
    rw [hp] at e
    rw [Nat.mul_sub_one]
    have : 2 ^ xl ≤ 2 ^ xl * 2 ^ (hk - xl) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  conv_lhs => rw [← List.take_append_drop xl pt]
  rw [eqAtF_append, ht, hw, eqAtF_mod (pt.take xl), ht, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hj, zero_add,
    ← hd, eqAtF_ones, selXF, prodF_eq_prod]

omit [CharP F 2] in
/-- **The messages split at `2^hk − 2^xl`** (`msgOm_mle`). -/
theorem msgOmF_mle (hxl : xl ≤ hk) {pt : List F} (hpt : pt.length = hk) :
    ∑ k ∈ range (2 ^ hk), eqAtF pt k * msgOmF hk xl M X lam k =
      ∑ x ∈ range (ksSplitN hk xl), eqAtF pt x * ∑ l ∈ range 17, eqAtF lam l * kF (M x l) +
        selXF xl pt * ∑ x ∈ range (2 ^ xl), eqAtF (pt.take xl) x *
          ∑ l ∈ range 17, eqAtF lam l * kF (X x l) := by
  rw [show range (2 ^ hk) = range (ksSplitN hk xl + 2 ^ xl) by rw [Lvm.KG.ksSplitN_add hxl],
    Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [msgOmF, ksMsg, if_pos (Finset.mem_range.1 hx)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    simp only [msgOmF, ksMsg, if_neg (show ¬ ksSplitN hk xl + j < ksSplitN hk xl by omega),
      Nat.add_sub_cancel_left, eqAtF_split hxl hpt hj']
    ring

/-- **The `KS` link sumcheck's end** at `ρ'`, in V_S's closed forms (`Fks_end`). -/
theorem FksF_end (hxl : xl ≤ hk) (hnd : rows.Nodup) (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hk)
    {rho pt : List F} (hr : rho.length = hk) (hpt : pt.length = hk) :
    FksF hk xl rows ks Y M X lam rho pt =
      contShiftF rows rho pt * ∑ l ∈ range 25, eqAtF lam l * stepMleF hk pt (fun x ↦ Y x l) +
        eqEvalF rho pt * (∑ l ∈ range 25, eqAtF lam l * stepMleF hk pt (fun x ↦ ks (x + 2 ^ hk * l)) +
          ∑ l ∈ range 17, eqAtF lam l * ∑ x ∈ range (ksSplitN hk xl), eqAtF pt x * kF (M x l) +
          selXF xl pt * ∑ l ∈ range 17, eqAtF lam l * stepMleF xl (pt.take xl) (fun x ↦ X x l)) := by
  rw [FksF, cubeSumF_full _ hpt, ← contShiftF_eq hk hnd hrows]
  have hee : ∑ k ∈ range (2 ^ hk), eqAtF pt k * eqAtF rho k = eqEvalF rho pt := by
    rw [← sum_eqAtF_mul_eqAtF rho pt (by rw [hr, hpt]), hr]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hy : ∑ k ∈ range (2 ^ hk), eqAtF pt k * yOmF Y lam k =
      ∑ l ∈ range 25, eqAtF lam l * stepMleF hk pt (fun x ↦ Y x l) := by
    simp only [yOmF, stepMleF, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hin : ∑ k ∈ range (2 ^ hk), eqAtF pt k * inOmF hk ks lam k =
      ∑ l ∈ range 25, eqAtF lam l * stepMleF hk pt (fun x ↦ ks (x + 2 ^ hk * l)) := by
    simp only [inOmF, stepMleF, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hm : ∀ (n : ℕ) (a : List F) (Z : ℕ → ℕ → K), ∑ x ∈ range n, eqAtF a x *
      ∑ l ∈ range 17, eqAtF lam l * kF (Z x l) =
      ∑ l ∈ range 17, eqAtF lam l * ∑ x ∈ range n, eqAtF a x * kF (Z x l) := fun n a Z ↦ by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hee, hy, Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _, Finset.sum_add_distrib, hin,
    msgOmF_mle hk xl M X lam hxl hpt, hm, hm]
  simp only [stepMleF]
  ring

end KSAlg

/-! ## Statement 7: `KS` and its link -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- **Statement 7 (`ksSpecE2`)**: the `KS` Keccak phase with caller claims at `E2` (`callerSpec` with
`nt` tied lanes), at `L₀ = 1`: from doom of "the region is valid, the tied lanes are the
permutation's output, and `R`" to doom of "the row claim on the column, the committed outputs'
word claims, the tied lanes' word claims at `r`, and `R`". Lead `0`; every ground group `≤ εS`; the
row switch's group with the follower's `T`. -/
theorem ksSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (P nt : ℕ) (hnt : nt ≤ 25)
    (qk : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop)
    (hrT : (∑ _i ∈ range 7, errE 1) + T ≤ εS) :
    Nonempty (Spec (callerProgE2 (P + 4))
      (Doomed C (fun q ↦ RegionValid (P + 4) (qk q) ∧ OutRel (P + 4) nt (qk q) (Y q) ∧ R q))
      (fun out hist ↦ out.1.length = P + 4 ∧ out.2.1.length = 25 ∧
        Doomed C (fun q ↦ CallerClaimsE2 (P + 4) nt (qk q) (Y q) out ∧ R q) hist) εS 0 T) := by
  refine ⟨(callerSpecV hst hcard P nt hnt qk Y R (by simpa using hrT)).mono (fun _ h ↦ h)
    (fun out _ ⟨h1, h2, hd⟩ ↦ ⟨h1, h2, Doomed.mono hd fun q ⟨⟨hrow, hcol, htied⟩, hR⟩ ↦
      ⟨hrow, hcol, htied, hR⟩⟩) le_rfl le_rfl le_rfl⟩

/-- **Statement 7 (`ksLinkSpecE2`)**: the `KS` sponge link at `E2` (`ksLinkSpec`), at `L₀ = 1`: from
doom of the sponge link and `R` to doom of the four combined claims at `ρ'` and `R`. Lead `0`; the
coordinates `c = 1`, the shift rounds `c = 2`, the follower's `T` after the four scalars. -/
theorem ksLinkSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (hk xl : ℕ)
    (hxl : xl ≤ hk) (rows : List ℕ) (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hk) (ks : β → ℕ → K) (Y M X : β → ℕ → ℕ → K)
    (R : β → Prop) (hT : T ≤ εS) :
    Nonempty (Spec (ksLinkProgE2 hk xl rows)
      (Doomed C (fun q ↦ SpongeLink hk rows (ks q) (Y q) (ksMsg (ksSplitN hk xl) (M q) (X q)) ∧ R q))
      (fun out hist ↦ out.2.1.1.length = hk ∧ Doomed C (fun q ↦
        KsClaimsE2 hk xl (ks q) (Y q) (M q) (X q) (out.1.drop hk) out.2.1.1 out.2.2 ∧ R q) hist)
      εS 0 T) := by
  have h0 : 0 ∉ rows := fun h ↦ by have := hrows 0 h; omega
  have hz1 : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + 0 ≤ εS := by
    rw [add_zero, errG_grpEpsE]; exact table_arch7_εS.1
  have hs2 : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS := by
    rw [add_zero, errG_grpEpsE]; exact table_arch7_εS.2.1
  exact ⟨((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ ksDeltaF hk xl rows (ks q) (Y q) (M q) (X q)) R (n := hk + 5) (m := hk + 4)
      le_rfl hz1).mono
    (fun hist (hd : Doomed C (fun q ↦ SpongeLink hk rows (ks q) (Y q)
        (ksMsg (ksSplitN hk xl) (M q) (X q)) ∧ R q) hist) ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨spongeLink_of_zeroF hk xl rows (ks q) (Y q) (M q) (X q) hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kchal ↦
  if hc : kchal.length = hk + 5 then
    ((sumcheckGSpec (T := 0) hst hcard R
        (FksF_plain hk xl rows (kchal.drop hk) ks Y M X (kchal.take hk)) (count := 3)
        (by norm_num) (by norm_num) (g := gC2) (by norm_num) hs2 hk [] 0 (by simp)).mono
      (fun _ (hd : kchal.length = hk + 4 + 1 ∧ Doomed C (fun q ↦
          ZeroOnF (ksDeltaF hk xl rows (ks q) (Y q) (M q) (X q)) kchal (hk + 5) ∧ R q) _) ↦
        Doomed.mono hd.2 fun q ⟨hcl, hR⟩ ↦
          ⟨ks_zero_of_claimF hk xl rows (ks q) (Y q) (M q) (X q) h0
            (fun i hi ↦ (hrows i hi).2) hc hcl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kshift ↦
    if hs : kshift.1.length = hk then
      ((e2ReadsSpec (T := T) hst
          (fun q ↦ kshift.2 = FksF hk xl rows (ks q) (Y q) (M q) (X q) (kchal.drop hk)
            (kchal.take hk) ([] ++ kshift.1) ∧ R q) hT 3).mono
        (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vals ↦
      (Spec.require (Post := fun _ hist ↦ Doomed C (fun q ↦
          KsClaimsE2 hk xl (ks q) (Y q) (M q) (X q) (kchal.drop hk) kshift.1 vals ∧ R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q ⟨⟨h1, h2', h3, h4⟩, hR⟩ ↦ ⟨by
          rw [List.nil_append, FksF_end hk xl rows (ks q) (Y q) (M q) (X q) _ hxl hnd hrows
            (by simp [hc]) hs, hcond, h1, h2', h3, h4], hR⟩)).bind' fun _ ↦
      (Spec.ret (kchal, kshift, vals)).mono (fun _ hd ↦ ⟨hs, hd⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

end Lvm.E2V

end ScopeLvmE2VKS

section ScopeLvmWiringXF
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

end ScopeLvmWiringXF

section ScopeLvm6KStmt
-- New for lvm6 K1: the frozen statements of the tree batch and the sponge batch (BLUEPRINT §2.3 v3,
-- §5 T1/T2; `FORMAT6.md` §6.2, §6.3, §S). Frozen 2026-11-22 (`docs/lvm6/stages/K1-keccak.md`): a proof
-- never changes them.




/-!
# The tree and sponge batches: relations, claims and frozen statements

Category A (specification of intent). The stack `q : ℕ → K` holds slot `o` of heap row `x` at
index `x + 2^κ·o` (`κ = logN + 1` row bits, slot high; BLUEPRINT §2.2).

* **`TreeOkG κ q h`** (BLUEPRINT §2.3, relation `TreeOk(q, h)` with the committed middle state): (W) parent row `k ≠ 0`'s slots
  `0 … 3` are the output lanes `0 … 3` of row `2k`, and every parent row's (row 0 included)
  slots `4 … 7` are those of row `2k + 1`; (R) row 0's slots `4 … 7` are the words of `h`; (G)
  every row's middle state (slots `8 … 32`) is 12 rounds of its input lanes `inTree`
  (`nodeLanes` of slots `0 … 7` on rows `< 2^(κ−1)`, `itemLanes` of slots `0 … 3` on the leaf
  rows), and its output is 12 more rounds (virtual, `outW`). Leaf rows' slots `4 … 7` and row 0's
  slots `0 … 3` are unconstrained.
* `TreeOkGStmt`: `TreeOkG (k+1) q h → TreeOkAt k q h` (WP S's relation, `Lvm6StmtTree`; S's
  `treeOk_sound` then gives `dataRoot (blocksOfAt k q) = h`). `Stack` is S's.
* `treeCols κ h out`: the 13 column claims the tree batch leaves on the stack (§6.2: 8 wiring
  claims at `(ρ, 0)`, 4 Boolean root claims at row 0, the middle-state claim `c_out`), and the 64
  slice claims (`SlicesTrue6`) at the input end's point.
* **`TreeSpecStmt κ`** (T2, `treeSpec`): the tree batch `treeProg κ` in the doom calculus, S1's
  `ksSpecE2` shape: from doom of `TreeOkG ∧ R` to doom of `TreeClaims ∧ R`, lead `0`, every group
  `≤ εS = 7·2^-131`, at one candidate.
* **`SpongeSpecStmt h nt`**: the sponge caller `spCaller6 h` (the v6 core inside season 1's
  caller): from doom of `RegionValid ∧ OutRel ∧ R` (season 1's sponge relation) to doom of the
  middle word claim, the 64 slice claims and the tied lanes' claims. The sponge link is season
  1's `ksLinkSpecE2`, unchanged (FORMAT6 §T: CB).
* **`TreeBridgeStmt`**: `TreeSpecStmt` at every `κ ≥ 5` gives WP S's `Stmt.treeSpec treeProgS`
  (`treeProgS` maps the output to S's `TreeOut`; it fails outside `M = logN + 7`, `logN ≥ 4`).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (roundsFrom laneWord inState RegionValid)
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal

/-! ## The stack and the tree relation -/

/-- The words of slots `base … base + 3` of row `x`, as lanes. -/
def wordsAt (κ : ℕ) (q : Stack) (x base : ℕ) : ℕ → UInt64 := fun j ↦ K.lane (q (x + 2 ^ κ * (base + j)))

/-- **Row `x`'s input lanes** (zero-midstate `D = 24, S = 1`): `nodeLanes` of slots `0 … 7` on
the parent rows `x < 2^(κ−1)`, `itemLanes` of slots `0 … 3` on the leaf rows. -/
def inTree (κ : ℕ) (q : Stack) (x : ℕ) : KeccakState :=
  if x < 2 ^ (κ - 1) then nodeLanes (wordsAt κ q x 0) (wordsAt κ q x 4) else itemLanes (wordsAt κ q x 0)

/-- Row `x`'s output lane `m` (virtual): full 24 rounds of `inTree`. -/
def outW (κ : ℕ) (q : Stack) (x m : ℕ) : K := laneWord (roundsFrom 0 24 (inTree κ q x)) m

/-- **The zero-midstate tree relation** (`D = 24, S = 1`, slots `0 … 7`): what the tree batch's
reduction proves directly, without any committed middle state. -/
structure TreeOkG (κ : ℕ) (q : Stack) (h : Digest) : Prop where
  /-- (W) slots `0 … 3` of parent row `k ≠ 0` are row `2k`'s output lanes `0 … 3`. -/
  wl : ∀ k, 1 ≤ k → k < 2 ^ (κ - 1) → ∀ m < 4, q (k + 2 ^ κ * m) = outW κ q (2 * k) m
  /-- (W) slots `4 … 7` of every parent row (row 0 included) are row `2k + 1`'s. -/
  wr : ∀ k < 2 ^ (κ - 1), ∀ m < 4, q (k + 2 ^ κ * (4 + m)) = outW κ q (2 * k + 1) m
  /-- (R) row 0's slots `4 … 7` are the words of `h`. -/
  root : ∀ m < 4, q (2 ^ κ * (4 + m)) = K.ofLane (dLane h m)

/-- **`TreeOkG` implies WP S's `TreeOkAt`** (statement; `treeOkG_treeOkAt`): with `κ = k + 1`, the
middle state is mechanism, so S's `treeOk_sound` gives the data root. -/
def TreeOkGStmt : Prop :=
  ∀ (k : ℕ) (q : Stack) (h : Digest), TreeOkG (k + 1) q h → TreeOkAt k q h

/-- **Non-vacuity of `TreeOkG`** (statement): every `2^k` blocks have a stack with the honest
middle states satisfying `TreeOkG` for their root, whose blocks they are. -/
def TreeOkGHonestStmt : Prop :=
  ∀ (k : ℕ) (xs : List Digest), xs.length = 2 ^ k →
    ∃ q : Stack, TreeOkG (k + 1) q (dataRoot xs) ∧ blocksOfAt k q = xs

/-! ## The claims -/

/-- A column claim on a table of `2^n` words: the point and the value. -/
abbrev SClaim : Type := List E2 × E2

/-- A column claim holds on `q` (`n` variables): its point has `n` coordinates and `q̃` there is
the value. -/
def ColTrue (n : ℕ) (q : ℕ → K) (c : SClaim) : Prop := c.1.length = n ∧ stepMleK n c.1 q = c.2

/-- The 64 bit-slice claims hold on `q` (`n` variables) at `pt`. -/
def SlicesTrue6 (n : ℕ) (q : ℕ → K) (pt s : List E2) : Prop :=
  pt.length = n ∧ s.length = 64 ∧ ∀ i < 64,
    s.getD i 0 = ∑ x ∈ range (2 ^ n), eqAtF pt x * bitF ((q x).toBitVec.getLsbD i)

/-- **The tree batch's 12 column claims** (zero-midstate `D = 24, S = 1`, `M = κ + 4`): wiring
`q̃((ρ, 0), slot m, 0) = D⁰_m + eq(ρ, 0)·δ_m` and `q̃((ρ, 0), slot 4+m, 0) = D¹_m`; root
`q(row 0, slot 4+m, 0) = h_m`. No middle-state `c_out` claim. -/
def treeCols (κ : ℕ) (h : Digest) (out : TreeOut) : List SClaim :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3 ++ [0],
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0], out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 3 ++ [0], kF (K.ofLane (dLane h m))))

/-- **The claims the tree batch leaves**: the 12 column claims and the 64 slice claims on `κ + 4` vars. -/
def TreeClaims (κ : ℕ) (q : Stack) (h : Digest) (out : TreeOut) : Prop :=
  (∀ c ∈ treeCols κ h out, ColTrue (κ + 4) q c) ∧ SlicesTrue6 (κ + 4) q out.en.pt out.en.s

/-- The lengths of the tree batch's output (zero-midstate `16:1` RMFE `D = 24, S = 1`, `M = κ + 4`). -/
def TreeShape (κ : ℕ) (out : TreeOut) : Prop :=
  out.δ.length = 4 ∧ out.ρ.length = κ - 1 ∧ out.dd.length = 8 ∧ out.o.length = 25 ∧
    out.hd.lanes.length = 5 ∧ ClaimShapeF (κ - 5) out.hd.claim ∧
    out.en.ϱ.length = 8 ∧ out.en.pt.length = κ + 4 ∧ out.en.s.length = 64

/-! ## The frozen phase statements -/

/-- **T2, `treeSpec`** (statement): the tree batch of `2^κ` rows, from doom of `TreeOkG ∧ R` to
doom of the claims it leaves and `R`; lead `0`; every group `≤ εS` at one candidate; the
follower's lead `T` after the slices. -/
def TreeSpecStmt (κ : ℕ) : Prop :=
  ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
    ∀ (stk : β → Stack) (h : Digest) (R : β → Prop) (T : ℝ≥0∞), T ≤ εS →
      Nonempty (Spec (treeProg κ) (Doomed C (fun q ↦ TreeOkG κ (stk q) h ∧ R q))
        (fun out hist ↦ TreeShape κ out ∧
          Doomed C (fun q ↦ TreeClaims κ (stk q) h out ∧ R q) hist) εS 0 T)

/-! ## The bridge to WP S's statement layer (`Lvm6StmtPhase`) -/

/-- **The 12 column claims in FORMAT6 §6.5's order** (no middle-state `c_out` claim). -/
def treeColsS (κ : ℕ) (h : Digest) (out : TreeOut) : List SClaim := treeCols κ h out

theorem treeColsS_perm (κ : ℕ) (h : Digest) (out : TreeOut) :
    (treeColsS κ h out).Perm (treeCols κ h out) :=
  List.Perm.refl _

/-- The tree batch's output as WP S's `TreeOut`: the 64 slices, and the 12 column claims with the
weights `eq(pt, ·)`. -/
def toS (κ : ℕ) (h : Digest) (out : TreeOut) : Lvm6.TreeOut :=
  ⟨⟨out.en.pt, fun z ↦ out.en.s.getD z 0⟩, (treeColsS κ h out).map fun c ↦ (fun pt ↦ eqPt c.1 pt, c.2)⟩

/-- **The tree phase in WP S's form**: `treeProg (logN + 1)` with its output mapped by `toS`; it
fails outside the shapes it serves (`M = logN + 5`, `logN ≥ 4`; `P17` has `17`, `22`). -/
def treeProgS (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN then
    treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
  else VerifierProgram.fail

/-- **The bridge** (statement): `treeSpec` at every `κ ≥ 5` gives S's `Stmt.treeSpec treeProgS`. -/
def TreeBridgeStmt : Prop := (∀ κ, 5 ≤ κ → TreeSpecStmt κ) → Stmt.treeSpec treeProgS

end Lvm6.K

end ScopeLvm6KStmt

section ScopeLvm6KGroup
-- New for lvm6 K1: `gPoint g n` (`G(g) D(n)`) through F1's canonical group rule (`Lvm6FSGroup`: `grp6`,
-- `doomGrp6`): the program equation and the per-draw union bound for F1's joint escape `grpEsc`.



/-!
# The group rule `G(g) D(n)` for K1

F1's `doomGrp6` is the doom rule of a ground group (`grp6 g n`: nonce, ground draw with its proof of
work, `n` further draws), priced by the joint escape `grpEsc g n P`.

* `gPoint_eq_grp6`: K1's `gPoint g n` is F1's `grp6 g n` (`dDraws` is F1's `drawsE2`; `grp6_eq`);
* `grpEsc_union`: when each draw makes a candidate not alive alive with probability at most `e`
  (season 1's per-coordinate form at `g = 0`), the group's joint escape is at most `2^-g·(n+1)·e`;
* **`gPointSpec`**: `doomGrp6` for `gPoint` with that bound, at one candidate.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open Lvm.E2V
open Finset
open scoped ENNReal

theorem dDraws_eq : ∀ n, dDraws n = drawsE2 n
  | 0 => rfl
  | n + 1 => by
    show (dDraw >>= fun x ↦ dDraws n >>= fun xs ↦ pure (x :: xs)) = _
    rw [dDraws_eq n]; rfl

/-- **K1's `gPoint` is F1's group** `grp6`. -/
theorem gPoint_eq_grp6 (g n : ℕ) : gPoint g n = grp6 g n := by
  rw [grp6_eq, gPoint]
  simp only [dDraws_eq]

/-! ## Escapes -/

theorem powOK_zero (c : E) : powOK 0 c :=
  (powOK_iff_lane2 (g := 0) (by norm_num) c).2 (kToNat_lt _)

theorem avgE_add_const (f : E → ℝ≥0∞) (k : ℝ≥0∞) : avgE (fun c ↦ f c + k) = avgE f + k := by
  unfold avgE
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- The draw with the proof of work: the escape `e` stated at `g = 0` is discounted by `2^-g`. -/
theorem avgE_powOK_disc {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) {e : ℝ≥0∞}
    (h : avgE (fun c ↦ indE (powOK 0 c ∧ P (e2OfE c))) ≤ e) :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * e := by
  classical
  rw [avgE_powOK_prod hg]
  rw [avgE_powOK_prod (by norm_num), pow_zero, one_mul] at h
  gcongr

theorem avgE_powOK (g : ℕ) (hg : g ≤ 64) : avgE (fun c ↦ indE (powOK g c)) = (2 : ℝ≥0∞)⁻¹ ^ g := by
  classical
  have h := avgE_powOK_prod hg (fun _ : E2 ↦ True)
  simp only [and_true] at h
  rw [h, Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ, card_E2, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- **Further draws** (the union bound): with `pre` drawn, `n` more draws make a candidate alive with
probability at most `n·e` beyond its current indicator. -/
theorem avgN_union (A : List E2 → Prop) (e : ℝ≥0∞)
    (hesc : ∀ acc, ¬ A acc → avgE (fun c ↦ indE (powOK 0 c ∧ A (acc ++ [e2OfE c]))) ≤ e) :
    ∀ (n : ℕ) (pre : List E2),
      avgN n (fun cs ↦ indE (A (pre ++ cs.map e2OfE))) ≤ indE (A pre) + n * e
  | 0, pre => by simp [avgN]
  | n + 1, pre => by
    simp only [avgN]
    calc avgE (fun c ↦ avgN n fun cs ↦ indE (A (pre ++ (c :: cs).map e2OfE)))
        ≤ avgE (fun c ↦ indE (A (pre ++ [e2OfE c])) + n * e) := avgE_mono fun c ↦ by
          have := avgN_union A e hesc n (pre ++ [e2OfE c])
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using this
      _ = avgE (fun c ↦ indE (A (pre ++ [e2OfE c]))) + n * e := avgE_add_const _ _
      _ ≤ indE (A pre) + ((n + 1 : ℕ) : ℝ≥0∞) * e := by
          rw [Nat.cast_succ, add_mul, one_mul, add_comm (↑n * e) e, ← add_assoc]
          gcongr
          by_cases ha : A pre
          · simp only [indE, ha, if_true]
            exact (avgE_indE_le_one _).trans le_self_add
          · simp only [indE, ha, if_false, zero_add]
            exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨powOK_zero c, h⟩).trans (hesc pre ha)

/-- **The group's joint escape from per-draw escapes**: `≤ 2^-g·(n+1)·e` for a candidate not alive. -/
theorem grpEsc_union {g : ℕ} (hg : g ≤ 64) (n : ℕ) (A : List E2 → Prop) (e : ℝ≥0∞)
    (hesc : ∀ acc, ¬ A acc → avgE (fun c ↦ indE (powOK 0 c ∧ A (acc ++ [e2OfE c]))) ≤ e)
    (h0 : ¬ A []) : grpEsc g n A ≤ (2 : ℝ≥0∞)⁻¹ ^ g * ((n + 1 : ℕ) * e) := by
  classical
  unfold grpEsc
  calc avgE (fun c ↦ if powOK g c then avgN n (fun cs ↦ indE (A (e2OfE c :: cs.map e2OfE))) else 0)
      ≤ avgE (fun c ↦ indE (powOK g c ∧ A ([] ++ [e2OfE c])) + n * e * indE (powOK g c)) :=
        avgE_mono fun c ↦ by
          split_ifs with hp
          · have := avgN_union A e hesc n [e2OfE c]
            simp only [List.singleton_append] at this
            simp only [indE, hp, true_and, if_true, mul_one, List.nil_append]
            exact this
          · exact zero_le
    _ = avgE (fun c ↦ indE (powOK g c ∧ A ([] ++ [e2OfE c]))) +
          n * e * avgE (fun c ↦ indE (powOK g c)) := by
        unfold avgE
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum (s := univ) (a := (n : ℝ≥0∞) * e)]
        ring
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ g * e + n * e * (2 : ℝ≥0∞)⁻¹ ^ g := by
        rw [avgE_powOK g hg]
        gcongr
        exact avgE_powOK_disc hg (fun y ↦ A ([] ++ [y])) (hesc [] h0)
    _ = (2 : ℝ≥0∞)⁻¹ ^ g * ((n + 1 : ℕ) * e) := by push_cast; ring

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- **The group rule `G(g) D(n)` for `gPoint`** (F1's `doomGrp6`): from doom of `A []` to doom of
`A pt` at the `n + 1` coordinates `pt`; lead `0`; the group `2^-g·(n+1)·e + T ≤ εmax` at one
candidate. -/
noncomputable def gPointSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) {g : ℕ} (hg : g ≤ 64)
    (n : ℕ) (A : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (powOK 0 c ∧ A (acc ++ [e2OfE c]) q)) ≤ e)
    {εmax T : ℝ≥0∞} (hε : εmax < 1)
    (he : (2 : ℝ≥0∞)⁻¹ ^ g * ((n + 1 : ℕ) * e) + T ≤ εmax) :
    Spec (gPoint g n) (Doomed C (A [])) (fun l h ↦ l.length = n + 1 ∧ Doomed C (A l) h) εmax 0 T :=
  Spec.congr (gPoint_eq_grp6 g n).symm <|
    doomGrp6 hst hcard (A []) A ((2 : ℝ≥0∞)⁻¹ ^ g * ((n + 1 : ℕ) * e))
      (fun q hq ↦ grpEsc_union hg n (fun l ↦ A l q) e (fun acc h ↦ hesc acc q h) hq) hε
      (by rw [Nat.cast_one, one_mul]; exact he)

end Lvm6.K

end ScopeLvm6KGroup

section ScopeLvm6KLayer
-- New for lvm6 (Strike 2B-RMFE): the v6 `16:1` packed RMFE Keccak layer (`Shape.tape`, `D = 24, S = 1`)
-- in the doom calculus: `layerSpec6`, `layersSpec6` (from certified `wt-final-bridge/Lvm6KLayer.lean`).


/-!
# The v6 `16:1` packed RMFE layers (`Shape.tape`)

`layer6Sh sh` is `layer6` at a GKR shape (`layer6 = layer6Sh Shape.tape`, `layers6_eq`). `layerSpec6`,
`layersSpec6`: K0's statements for the program without `e2Sep` (groups `(46, 6)`, `(3, 2)` per round,
`(2, 2)` for `β`; lead `0`).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- `layer6` at the GKR shape `sh`. -/
def layer6Sh (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- The layers at `sh`. -/
def layers6Sh (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6Sh sh logSteps step claim >>= fun c ↦ layers6Sh sh logSteps steps c

theorem layers6_eq (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KClaim E2),
    layers6 logSteps steps claim = layers6Sh Shape.tape logSteps steps claim
  | [], _ => rfl
  | step :: steps, claim => by
    rw [layers6, layers6Sh]
    exact congrArg _ (funext fun c ↦ layers6_eq logSteps steps c)

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **One normalized `16:1` packed RMFE layer of the GKR at `E2`**: from doom of "the claim holds
of the states after the round" to doom of "the next claim holds of the states before it". Lead `0`;
groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpec6 {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6Sh sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF hsh (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s = (GpolyF (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
      fun s ↦
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FPF_eqFamily P s claim.weights Tq claim.point hshape.2.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.length = P + 1 then
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2N hst hcard R Tq P claim hshape s res.2 hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The normalized layers at a shape at `E2`, from depth `d`**: lead `0`;
each layer's groups `(46, 6)`, `(3, 2)`, `(2, 2)` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpec6 {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = sh.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (layers6Sh sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6 (T := T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec6 (T := 0) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpec6 hsh hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K

end ScopeLvm6KLayer

section ScopeLvm6VTwK
-- New for lvm6 (Strike 2B): fast twin of the zero-midstate tree input end (`treeEnd6`, 4 rounds, slots `0..7`)
-- in the word field, plus `KClaimF` / `EndOutF` shared with `Lvm6KMultiTw`.



set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm6.K
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## The tree end sum in exchanged order -/

section Gen

variable {F : Type} [Field F]

/-- The byte-shift pull-back on a weight function (`shW`). -/
def shG (w : ℕ → F) (o z : ℕ) : F := if z < 56 then w (64 * o + z + 8) else w (64 * (o + 1) + z - 56)

/-- **The zero-midstate tree end's sum, slot by slot** (`slots 0..7`):
`Σ_{o<8} e(o)·(A + B·[o < 4])·Σ_z shG(w, o, z)·s_z`. -/
def treeFast (A B : F) (e w s : ℕ → F) : F :=
  ∑ o ∈ range 8, e o * ((A + if o < 4 then B else 0) * ∑ z ∈ range 64, shG w o z * s z)

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_treeFast (A B : F) (e w s : ℕ → F) :
    φ (treeFast A B e w s) = treeFast (φ A) (φ B) (φ ∘ e) (φ ∘ w) (φ ∘ s) := by
  simp only [treeFast, shG, map_sum, map_mul, map_add, apply_ite (⇑φ), map_zero, Function.comp]

end Gen

theorem sum_range_trunc {F : Type} [AddCommMonoid F] (f : ℕ → F) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → f i = 0) : ∑ i ∈ range n, f i = ∑ i ∈ range m, f i :=
  (sum_subset (range_mono hmn) fun i hi hni =>
    h i (by simpa using hni) (by simpa using hi)).symm

/-- **K1's zero-midstate tree-end sum is `treeFast`.** -/
theorem treeSum_eq (rtop ϱtop : E2) (w ϱs s : List E2) :
    ∑ z ∈ range 64, treeWt rtop ϱtop w ϱs z * s.getD z 0 =
      treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
        (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold treeWt treeFast
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o ho => ?_
  have ho : o < 8 := mem_range.1 ho
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [pwP, pwL, shW, shG, if_pos ho]
  split_ifs <;> ring

/-! ## Claims and end outputs in the word field -/

/-- A Keccak claim in the word field (weights in an array). -/
structure KClaimF where
  value : FE2
  mu : List FE2
  point : List FE2
  weights : Array FE2

/-- Its value in `E2`. -/
def KClaimF.dec (c : KClaimF) : KClaim E2 :=
  ⟨FE2.toE2 c.value, c.mu.map FE2.toE2, c.point.map FE2.toE2, c.weights.toList.map FE2.toE2⟩

/-- An end's output in the word field. -/
structure EndOutF where
  ϱ : List FE2
  pt : List FE2
  s : List FE2

/-- Its value in `E2`. -/
def EndOutF.dec (o : EndOutF) : EndOut := ⟨o.ϱ.map FE2.toE2, o.pt.map FE2.toE2, o.s.map FE2.toE2⟩

theorem arr_getD (w : Array FE2) (j : ℕ) : w.getD j 0 = w.toList.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem toE2_arr_getD (w : Array FE2) (j : ℕ) : FE2.toE2 (w.getD j 0) = (w.toList.map FE2.toE2).getD j 0 := by
  rw [arr_getD, toE2_getD]

theorem toE2_optGetD (o : Option FE2) : FE2.toE2 (o.getD 0) = (o.map FE2.toE2).getD 0 := by
  cases o
  · exact toE2_zero'
  · rfl

/-- `C^t` on the array of weights. -/
def cWF (w : Array FE2) (bits : List ℕ) : FE2 := (bits.map fun j => w.getD j 0).sum

theorem toE2_cWF (w : Array FE2) (bits : List ℕ) : FE2.toE2 (cWF w bits) = cW (w.toList.map FE2.toE2) bits := by
  unfold cWF cW
  rw [← coe_tE, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact toE2_arr_getD w j

/-! ## The zero-midstate `16:1` RMFE tree end (8 rounds) -/

/-- `treeV'` in the word field (zero-midstate `16:1` RMFE). -/
def treeV'F (κ : ℕ) (c : KClaimF) : FE2 :=
  c.value + sumF c.mu *
    ((1 + c.point.getD (κ - 5) 0) * cWF c.weights cPbits +
      c.point.getD (κ - 5) 0 * cWF c.weights cLbits)

theorem toE2_treeV'F (κ : ℕ) (c : KClaimF) : FE2.toE2 (treeV'F κ c) = treeV' κ c.dec := by
  simp only [treeV'F, treeV', KClaimF.dec, toE2_add', toE2_mul', toE2_one', toE2_getD, toE2_cWF, toE2_sumF]

/-- The tree end's final sum in the word field (`ϱ` = the 8 round challenges: 4 low row bits + top bit + 3 slot bits). -/
def treeSumF (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let rtop := c.point.getD (κ - 5) 0
  let ϱtop := ϱ.getD 4 0
  let sA := s.toArray
  treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
    (eqAtF (ϱ.drop 5)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_treeSumF (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (treeSumF κ c ϱ s) = ∑ z ∈ range 64, treeWt (c.dec.point.getD (κ - 5) 0)
      ((ϱ.map FE2.toE2).getD 4 0) c.dec.weights ((ϱ.map FE2.toE2).drop 5) z * (s.map FE2.toE2).getD z 0 := by
  rw [treeSum_eq]
  simp only [treeSumF]
  rw [← coe_tE, map_treeFast]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [toE2_add', toE2_mul', toE2_one', toE2_getD, toE2_optGetD, KClaimF.dec]

/-- **Fast `treeEnd6 κ` (zero-midstate `16:1` RMFE, 8 rounds + `[0]` top bit).** -/
def fTreeEnd6 (κ : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 (treeV'F κ c) 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (κ - 5) ++ lv.1.drop 4 ++ [0], s⟩)

theorem tw_treeEnd6 (κ : ℕ) (c : KClaimF) : TwinF EndOutF.dec (treeEnd6 κ c.dec) (fTreeEnd6 κ c) := by
  rw [treeEnd6, ← toE2_treeV'F]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 _) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h : multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z ∈ range 64, treeWt (c.dec.point.getD (κ - 5) 0)
        ((scD lv).1.getD 4 0) c.dec.weights ((scD lv).1.drop 5) z * (s.map FE2.toE2).getD z 0 =
        FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s) := by
      rw [toE2_mul', toE2_treeSumF, toE2_multilinearEvalF, List.map_take]
      all_goals rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop, List.map_cons,
      List.map_nil, toE2_zero']

end Lvm6.V

end ScopeLvm6VTwK

section ScopeLvm6KNoCommit
-- New for lvm6 K1 (CAND-decision.md): the tree and sponge programs make no commitment, so the history's
-- commitments are unchanged across them (`Stmt.noCommit`'s body: every run has `commits l = []`).




/-!
# The K1 programs commit nothing

Season 1's `VerifierProgram.NoCommit` (`LvmCertSFrame`, closed under `bind`) for every K1 program, and
the run form `∀ h₀ l, p.Reach h₀ l → commits l = []` (`NoCommit.reach_commits`), which is WP S's
`Stmt.noCommit p`:

* **`treeProg_noCommit κ`**, **`spongeCore6_noCommit P inst output`**, **`spCaller6_noCommit h`**.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack
open VerifierProgram (NoCommit)

theorem nc_ret {α : Type} (a : α) : (pure a : VerifierProgram α).NoCommit := trivial

theorem nc_bind' {α γ : Type} {p : VerifierProgram α} {f : α → VerifierProgram γ} (hp : p.NoCommit)
    (hf : ∀ a, (f a).NoCommit) : (p >>= f).NoCommit := hp.bind hf

theorem nc_require (c : Prop) {inst : Decidable c} : (@VerifierProgram.require c inst).NoCommit := by
  unfold VerifierProgram.require; split <;> trivial

theorem nc_readScalar : VerifierProgram.readScalar.NoCommit := fun _ ↦ trivial

theorem nc_sampleChallenge : VerifierProgram.sampleChallenge.NoCommit := fun _ ↦ trivial

theorem nc_e2Read : e2Read.NoCommit := nc_bind' nc_readScalar fun _ ↦ nc_ret _

theorem nc_e2Reads : ∀ n, (e2Reads n).NoCommit
  | 0 => nc_ret _
  | n + 1 => by
    unfold e2Reads
    exact nc_bind' nc_e2Read fun _ ↦ nc_bind' (nc_e2Reads n) fun _ ↦ nc_ret _

theorem nc_e2Sample (g : ℕ) : (e2Sample g).NoCommit := by
  unfold e2Sample
  exact nc_bind' nc_readScalar fun _ ↦ nc_bind' nc_sampleChallenge fun _ ↦
    nc_bind' (nc_require _) fun _ ↦ nc_ret _

theorem nc_e2Samples (g : ℕ) : ∀ n, (e2Samples g n).NoCommit
  | 0 => nc_ret _
  | n + 1 => by
    unfold e2Samples
    exact nc_bind' (nc_e2Sample g) fun _ ↦ nc_bind' (nc_e2Samples g n) fun _ ↦ nc_ret _

theorem nc_kReads : ∀ n, (kReads n).NoCommit
  | 0 => nc_ret _
  | n + 1 => by
    unfold kReads kRead
    exact nc_bind' (nc_bind' nc_readScalar fun _ ↦ nc_ret _) fun _ ↦
      nc_bind' (nc_kReads n) fun _ ↦ nc_ret _

theorem nc_dDraws : ∀ n, (dDraws n).NoCommit
  | 0 => nc_ret _
  | n + 1 => by
    unfold dDraws dDraw
    exact nc_bind' (nc_bind' nc_sampleChallenge fun _ ↦ nc_ret _) fun _ ↦
      nc_bind' (nc_dDraws n) fun _ ↦ nc_ret _

theorem nc_gPoint (g n : ℕ) : (gPoint g n).NoCommit := by
  unfold gPoint
  exact nc_bind' (nc_e2Sample g) fun _ ↦ nc_bind' (nc_dDraws n) fun _ ↦ nc_ret _

theorem nc_roundPolyE2 (count : ℕ) (claim : E2) : ∀ mode, (roundPolyE2 count claim mode).NoCommit
  | none => by
    unfold roundPolyE2
    exact nc_bind' nc_e2Read fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦ nc_ret _
  | some _ => by
    unfold roundPolyE2
    exact nc_bind' (nc_e2Reads _) fun _ ↦ nc_ret _

theorem nc_sumcheckE2 (g count : ℕ) : ∀ (modes : List (Option E2)) (claim : E2),
    (sumcheckE2 g claim count modes).NoCommit
  | [], _ => nc_ret _
  | mode :: modes, claim => by
    unfold sumcheckE2
    exact nc_bind' (nc_roundPolyE2 count claim mode) fun _ ↦ nc_bind' (nc_e2Sample g) fun _ ↦
      nc_bind' (nc_sumcheckE2 g count modes _) fun _ ↦ nc_ret _

theorem nc_packRoundsN (g : ℕ) : ∀ (rs : List E2) (value : E2), (packRoundsN g rs value).NoCommit
  | [], _ => nc_ret _
  | r :: rs, value => by
    unfold packRoundsN
    exact nc_bind' (nc_roundPolyE2 3 value (some r)) fun _ ↦ nc_bind' (nc_e2Sample g) fun _ ↦
      nc_bind' (nc_packRoundsN g rs _) fun _ ↦ nc_ret _

theorem nc_layer6 (κ step : ℕ) (claim : KClaim E2) : (layer6 κ step claim).NoCommit := by
  unfold layer6 layerTailE2N
  generalize productBits = p
  generalize keccakLocalBits = b
  generalize (3 : ℕ) = c
  exact nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_require _) fun _ ↦
    nc_bind' (nc_e2Sample _) fun _ ↦ nc_bind' (nc_packRoundsN _ _ _) fun _ ↦
      nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
        nc_bind' (nc_require _) fun _ ↦ nc_bind' (nc_e2Sample _) fun _ ↦ nc_ret _

theorem nc_layers6 (κ : ℕ) (steps : List ℕ) :
    ∀ claim : KClaim E2, (layers6 κ steps claim).NoCommit := by
  induction steps with
  | nil => intro claim; exact nc_ret _
  | cons step steps ih =>
    intro claim
    rw [layers6.eq_2]
    unfold layer6 layerTailE2N
    generalize productBits = a
    generalize keccakLocalBits = b
    generalize (3 : ℕ) = c
    refine nc_bind' ?_ ih
    exact nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_require _) fun _ ↦
      nc_bind' (nc_e2Sample _) fun _ ↦ nc_bind' (nc_packRoundsN _ _ _) fun _ ↦
        nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
          nc_bind' (nc_require _) fun _ ↦ nc_bind' (nc_e2Sample _) fun _ ↦ nc_ret _

theorem nc_kHead6 (κ : ℕ) (inst output : List E2) : (kHead6 κ inst output).NoCommit := by
  unfold kHead6
  generalize List.range 24 = st
  generalize (4 : ℕ) = a
  exact nc_bind' (nc_gPoint _ _) fun _ ↦ nc_bind' (nc_layers6 κ _ _) fun _ ↦ nc_ret _

theorem nc_treeEnd6 (κ : ℕ) (claim : KClaim E2) : (treeEnd6 κ claim).NoCommit := by
  unfold treeEnd6
  generalize (64 : ℕ) = a
  generalize (8 : ℕ) = b
  exact nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
    nc_bind' (nc_require _) fun _ ↦ nc_ret _

theorem nc_treeProg (κ : ℕ) : (treeProg κ).NoCommit := by
  unfold treeProg
  generalize (4 : ℕ) = a
  generalize (8 : ℕ) = b
  generalize (21 : ℕ) = c
  exact nc_bind' (nc_kReads _) fun _ ↦ nc_bind' (nc_gPoint _ _) fun _ ↦
    nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_e2Sample _) fun _ ↦
      nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_kHead6 κ _ _) fun _ ↦
        nc_bind' (nc_treeEnd6 _ _) fun _ ↦ nc_ret _

/-! ## The run form (`Stmt.noCommit`) -/

/-- **The tree batch commits nothing.** -/
theorem treeProg_noCommit (κ : ℕ) : Stmt.noCommit (treeProg κ) :=
  fun _ _ hl ↦ (nc_treeProg κ).reach_commits hl

end Lvm6.K

end ScopeLvm6KNoCommit

section ScopeLvm6KProgS6
-- New for lvm6 K2: the tree phase as `prog6` runs it (`Lvm6AsmProg.phases6`): `treeProgS29` with a guard
-- that also checks the four shape constants `Shape.treePart` reads (`κ`, `layers`, `prodLen`, `posRounds`).


/-!
# The tree phase of `prog6`: `treeProgS6`

`treeProgS29` (`Lvm6KTreeSpec`) runs `treeProg (logN + 1)` when `M = logN + 7` and `4 ≤ logN ≤ 28`.
Its operations are those of `Shape.treePart` only when the shape's `κ`, `layers`, `prodLen` and
`posRounds` are `logN + 1`, `12`, `47` and `11` (true at `P18`), so the phase used by `prog6`
checks these too, and fails otherwise:

* **`treeProgS6 sh x`**: `treeProgS29 sh x` under the four shape facts (`treeProgS6_eq`, in
  `Lvm6KS6`), else a rejection. Proved in `Lvm6KS6`: `treeSpecS6 : Stmt.treeSpec treeProgS6`,
  `treeProgS6_follows` (ASM's `PhasesFollow.tree`), `treeProgS6_noCommit`.

A fast twin of the verifier (WP V1b) replays this guard: it rejects every shape where one of the
seven facts fails.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- The five shape constants `Shape.treePart` reads, at their zero-midstate `16:1` RMFE `treeProg`
values (`P17`: `κ = 18`, `logN = 17`, 24 layers, `prodLen = 47`, `treeTape = true`, 11 posRounds). -/
def TreeShapeOK (sh : Lvm6.Shape) : Prop :=
  sh.κ = sh.logN + 1 ∧ sh.layers = 24 ∧ sh.prodLen = 47 ∧ sh.treeTape = true ∧ sh.posRounds = 11

instance (sh : Lvm6.Shape) : Decidable (TreeShapeOK sh) := by
  unfold TreeShapeOK; infer_instance

/-- **The tree phase of `prog6`**: `treeProgS29`'s guard (`M = logN + 5`, `4 ≤ logN ≤ 25`) and the
four shape constants of `Shape.treePart`; then `treeProg (logN + 1)`, its output mapped by `toS`. -/
def treeProgS6 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if TreeShapeOK sh then
    if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
      treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
    else VerifierProgram.fail
  else VerifierProgram.fail

end Lvm6.K

end ScopeLvm6KProgS6
end BroadPackedBundle0191

section BroadLvm6KMultiShapeB
-- Multi-segment (D = 4, S = 6, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra with `080` 9-round `(z, y)` local sumcheck (`E(4)`, `b_0` linear derivation,
-- degree-4 `β` batching at `gC4B = 3`) for Shape B. Purely Shape-B-local (zero changes to P17).




set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round sbit_lane laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Multi-segment shape constants (`D = 4, S = 6`, 9-round `(z, y)` + Layer-0 Gruen) -/

/-- Grind for the 9-coordinate `(r_seg:3, r_x:3, r_y:3)` start group (`G(4) D(8)`, `admits 9 4 = true`). -/
abbrev gSegB : ℕ := 4

/-- Grind for degree-4 `β`-batching of the 5 column evaluations `b_0..b_4` (`4 / 2^131 = 16 / 2^133 ≤ 25 / 2^133 = εS`). -/
abbrev gC4B : ℕ := 3

/-! ## Exact `GF(2^64)` pure-`eq` factorization of `x^z` (`z < 64`) -/

/-- `C_pow = ∏_{m=0}^5 (1 + x^{2^m}) = 0xFFFFFFFFFFFFFFFF ∈ GF(2^64)`. -/
def cPowFK : Lvm.FK := ⟨0xffffffffffffffff⟩

/-- `C_pow⁻¹ = 0x1d3a74e9d3a74e9c ∈ GF(2^64)`. -/
def cPowInvFK : Lvm.FK := ⟨0x1d3a74e9d3a74e9c⟩

/-- `ρ_m = x^{2^m} / (1 + x^{2^m}) ∈ GF(2^64)` for `m = 0..5`. -/
def rhoPowFK : List Lvm.FK :=
  [⟨0xfffffffffffffff7⟩, ⟨0x5555555555555553⟩, ⟨0xbbbbbbbbbbbbbbb5⟩,
   ⟨0xf4f4f4f4f4f4f4fc⟩, ⟨0x53a753a753a753a1⟩, ⟨0xba74e9d3ba74e9dd⟩]

/-- Multilinear `eq` evaluated in `Lvm.FK` for kernel verification. -/
def eqAtFK : List Lvm.FK → ℕ → Lvm.FK
  | [], _ => 1
  | r :: rs, idx => (if idx % 2 = 1 then r else 1 + r) * eqAtFK rs (idx / 2)

theorem cPowFK_mul_inv : cPowFK * cPowInvFK = 1 := by decide +kernel

theorem cPowFK_mul_eqAtFK : ∀ z : Fin 64,
    cPowFK * eqAtFK rhoPowFK z.val = ⟨UInt64.ofNat (2 ^ z.val)⟩ := by decide +kernel

/-- `C_pow` lifted to any `K`-algebra field `F`. -/
def cPowF {F : Type} [Field F] [Algebra K F] : F := kF (Lvm.FK.toBF64 cPowFK)

/-- `C_pow⁻¹` lifted to any `K`-algebra field `F`. -/
def cPowInvF {F : Type} [Field F] [Algebra K F] : F := kF (Lvm.FK.toBF64 cPowInvFK)

/-- `ρ` lifted to any `K`-algebra field `F` (`length = 6`). -/
def rhoPowF {F : Type} [Field F] [Algebra K F] : List F :=
  rhoPowFK.map fun x ↦ kF (Lvm.FK.toBF64 x)

theorem rhoPowF_length {F : Type} [Field F] [Algebra K F] : (rhoPowF (F := F)).length = 6 := rfl

theorem cPowF_mul_inv {F : Type} [Field F] [Algebra K F] : (cPowF (F := F)) * cPowInvF = 1 := by
  unfold cPowF cPowInvF
  rw [← map_mul, ← Lvm.FK.toBF64_mul, cPowFK_mul_inv, Lvm.FK.toBF64_one, map_one]

private theorem map_eqAtFK {F : Type} [Field F] [Algebra K F] :
    ∀ (rs : List Lvm.FK) (idx : ℕ),
      (kF (Lvm.FK.toBF64 (eqAtFK rs idx)) : F) = eqAtF (rs.map fun x ↦ kF (Lvm.FK.toBF64 x)) idx
  | [], _ => by simp [eqAtFK, eqAtF_nil, Lvm.FK.toBF64_one]
  | r :: rs, idx => by
    simp only [eqAtFK, List.map_cons, eqAtF_succ, Lvm.FK.toBF64_mul, ← map_eqAtFK rs]
    show algebraMap K F _ = _
    rw [map_mul]
    congr 1
    split_ifs
    · rfl
    · simp [Lvm.FK.toBF64_add, Lvm.FK.toBF64_one]

theorem cPowF_mul_eqAtF {F : Type} [Field F] [Algebra K F] {z : ℕ} (hz : z < 64) :
    (cPowF (F := F)) * eqAtF rhoPowF z = nF (2 ^ z) := by
  have h := congrArg (fun x ↦ (kF (Lvm.FK.toBF64 x) : F)) (cPowFK_mul_eqAtFK ⟨z, hz⟩)
  have h1 : (kF (Lvm.FK.toBF64 (cPowFK * eqAtFK rhoPowFK z)) : F) = (cPowF (F := F)) * eqAtF rhoPowF z := by
    rw [Lvm.FK.toBF64_mul]
    show algebraMap K F _ = _
    rw [map_mul]
    exact congrArg (cPowF * ·) (map_eqAtFK rhoPowFK z)
  exact h1.symm.trans h

/-- Composing consecutive `roundsFrom` segments. -/
theorem roundsFrom_add (s a b : ℕ) (h : s + a + b ≤ 24) (x : KeccakState) :
    roundsFrom (s + a) b (roundsFrom s a x) = roundsFrom s (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [roundsFrom_succ (by omega), show a + (b + 1) = (a + b) + 1 by omega,
      roundsFrom_succ (by omega), ih (by omega), Nat.add_assoc]

/-- `keccakF1600` is 24 rounds from round 0. -/
theorem keccakF_eq_roundsFrom24 (a : KeccakState) : keccakF1600 a = roundsFrom 0 24 a := by
  rw [keccakF_eq, show (12 : ℕ) = 0 + 12 by rfl, roundsFrom_add 0 12 12 (by norm_num)]

/-- Active row predicate for the 29/32-filled sponge (`x < 29 * 2 ^ (h - 5)`, i.e. `x < 3712` at `h = 12`). -/
abbrev activeRowB (h x : ℕ) : Prop := x < 29 * 2 ^ (h - 5)

/-- Active `(segment, row)` predicate inside `2 ^ (h + 3)`: `m < 6` and `x < 29 * 2 ^ (h - 5)`. -/
abbrev activeZB (h z : ℕ) : Prop := z / 2 ^ h < 6 ∧ z % 2 ^ h < 29 * 2 ^ (h - 5)

/-- 29/32 5-bit active-chunk mask in char 2 (`1 + eq(a, 29) + eq(a, 30) + eq(a, 31)`). -/
def activeMask29 {F : Type} [Field F] (a : List F) : F :=
  1 + eqAtF a 29 + eqAtF a 30 + eqAtF a 31

theorem two_pow_eq_29_add {h : ℕ} (hh : 5 ≤ h) : 2 ^ h = 29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 5 := ⟨h - 5, by omega⟩
  simp [pow_add]; ring

theorem two_pow_eq_32_mul {h : ℕ} (hh : 5 ≤ h) : 2 ^ h = 32 * 2 ^ (h - 5) := by
  have := two_pow_eq_29_add hh; omega

/-- Masked multilinear evaluation over the `29 * 2 ^ (h - 5)` active rows (`x < 3712` at `h = 12`). -/
def stepMleK29 {F : Type} [Field F] [Algebra K F] (h : ℕ) (point : List F) (f : ℕ → K) : F :=
  ∑ x ∈ range (29 * 2 ^ (h - 5)), eqAtF point x * algebraMap K F (f x)

/-- **Multi-segment sponge validity (`D = 4, S = 6`, 29/32 rows)**: each committed segment `m + 1` (`m < 5`) is
four rounds from segment `m` at every active instance `x < 29 * 2 ^ (h - 5)`. -/
def RegionValidB (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 5, ∀ x < 29 * 2 ^ (h - 5), inState h col (m + 1) x = roundsFrom (4 * m) 4 (inState h col m x)

/-- Output relation on the `29 * 2 ^ (h - 5)` active rows (`x < 3712` at `h = 12`). -/
def OutRel29 (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) : Prop :=
  ∀ l < nt, ∀ x < 29 * 2 ^ (h - 5), Y l x = laneWord (keccakF1600 (inState h col 0 x)) l

/-- By induction on `m < 6`, `RegionValidB` implies segment `m` is `4 * m` rounds from segment 0. -/
theorem RegionValidB_rounds {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) :
    ∀ m < 6, ∀ x < 29 * 2 ^ (h - 5), inState h col m x = roundsFrom 0 (4 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (4 * m) 4 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidB_rounds hv m (by omega) x hx, h1,
      show 4 * (m + 1) = 4 * m + 4 by omega]

/-- In particular, segment 3 (`slots 75..99`) is 12 rounds from segment 0 (`slots 0..24`). -/
theorem RegionValidB_half {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 29 * 2 ^ (h - 5)) :
    inState h col 3 x = roundsFrom 0 12 (inState h col 0 x) :=
  RegionValidB_rounds hv 3 (by norm_num) x hx

/-- Four rounds from segment 5 gives the full 24-round `keccakF1600` of segment 0. -/
theorem RegionValidB_out {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 29 * 2 ^ (h - 5)) :
    roundsFrom 20 4 (inState h col 5 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidB_rounds hv 5 (by norm_num) x hx, show (20 : ℕ) = 0 + 20 by rfl,
    roundsFrom_add 0 20 4 (by norm_num), keccakF_eq_roundsFrom24]

/-! ## Multi-segment states and round step (`D = 4, S = 6`) -/

/-- Round constant for segment `m < 6` at layer `step < 4`: round `4 * (m + 1) - step - 1`. -/
def layerRCB (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (4 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 6 segments. -/
def afterRoundB (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCB step m) (T m x) j

/-- The state `e` rounds into segment `m` (`4 * m` base round). -/
def segStateB (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (4 * m) e (I m x)

/-- The states at depth `d ≤ 4` (`4 - d` rounds into each segment), as bits. -/
def statesOfB (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateB I m (4 - d) x) j

theorem statesOfB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 4) (m x j : ℕ) (hm : m < 6)
    (hj : j < 1600) : statesOfB I d m x j = afterRoundB (statesOfB I (d + 1)) d m x j := by
  have e1 : 4 - d = (4 - (d + 1)) + 1 := by omega
  have hlt : 4 * m + (4 - (d + 1)) < 24 := by omega
  have e2 : 4 * (m + 1) - d - 1 = 4 * m + (4 - (d + 1)) := by omega
  rw [statesOfB, segStateB, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundB, layerRCB, e2]
  rfl

/-! ## Unpacked claims and layer algebra over `F` (`6` active segments in `2 ^ (h + 3)`) -/

section FieldAlg

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

/-- An unpacked claim's sum over the 6 active segments and `7 * 2^(h-3)` active rows in `2 ^ (h + 3)`. -/
def claimSumB (st : States) (h : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
    eqAtF point z * ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ h) (z % 2 ^ h) j)
  else 0

/-- A true unpacked multi-segment claim on `st`. -/
def ClaimTrueB (st : States) (h : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumB st h c.point c.weights

/-- Shape of an unpacked multi-segment claim (`point.length = h + 3`). -/
def ClaimShapeB (h : ℕ) (c : KClaim F) : Prop :=
  c.point.length = h + 3 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumB_congr {st st' : States} (h : ℕ)
    (hs : ∀ m x j, m < 6 → x < 29 * 2 ^ (h - 5) → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumB st h point w = claimSumB st' h point w := by
  unfold claimSumB
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [hs _ _ _ hm.1 hm.2 (Finset.mem_range.1 hj)]
  · rfl

omit [CharP F 2] in
theorem claimTrueB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 4) (h : ℕ) (c : KClaim F) :
    ClaimTrueB (statesOfB I d) h c ↔ ClaimTrueB (afterRoundB (statesOfB I (d + 1)) d) h c := by
  unfold ClaimTrueB
  rw [claimSumB_congr h (fun m x j hm _ hj ↦ statesOfB_round I hd m x j hm hj)]

/-- Sum of `eqAtF r x` over the `29 * 2 ^ (h - 5)` active rows equals `activeMask29 (r.drop (h - 5))` (char 2). -/
theorem sum_eqAtF_active29 {h : ℕ} (hh : 5 ≤ h) {r : List F} (hr : r.length = h) :
    ∑ y ∈ range (29 * 2 ^ (h - 5)), eqAtF r y = activeMask29 (r.drop (h - 5)) := by
  have h1 : 2 ^ h = 29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5) := two_pow_eq_29_add hh
  have htot : ∑ y ∈ range (2 ^ h), eqAtF r y = 1 := by
    have := sum_eqAtF r; rwa [hr] at this
  rw [h1, Finset.sum_range_add] at htot
  have htail : ∑ y ∈ range (3 * 2 ^ (h - 5)), eqAtF r (29 * 2 ^ (h - 5) + y) =
      eqAtF (r.drop (h - 5)) 29 + eqAtF (r.drop (h - 5)) 30 + eqAtF (r.drop (h - 5)) 31 := by
    have hsplit : r = r.take (h - 5) ++ r.drop (h - 5) := (List.take_append_drop (h - 5) r).symm
    have htl : (r.take (h - 5)).length = h - 5 := by simp [hr]
    rw [sum_range_mulK 3 (2 ^ (h - 5))]
    have hu : ∀ u ∈ range 3, ∑ y ∈ range (2 ^ (h - 5)), eqAtF r (29 * 2 ^ (h - 5) + (2 ^ (h - 5) * u + y)) =
        eqAtF (r.drop (h - 5)) (29 + u) := by
      intro u _
      have hterm : ∀ y ∈ range (2 ^ (h - 5)),
          eqAtF r (29 * 2 ^ (h - 5) + (2 ^ (h - 5) * u + y)) =
            eqAtF (r.take (h - 5)) y * eqAtF (r.drop (h - 5)) (29 + u) := by
        intro y hy
        have hy' := Finset.mem_range.1 hy
        conv_lhs => rw [hsplit]
        rw [eqAtF_append, htl, eqAtF_mod (r.take (h - 5)), htl,
          show 29 * 2 ^ (h - 5) + (2 ^ (h - 5) * u + y) = y + 2 ^ (h - 5) * (29 + u) by ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 5)), Nat.div_eq_of_lt hy', zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hs : ∑ y ∈ range (2 ^ (h - 5)), eqAtF (r.take (h - 5)) y = 1 := by
        have := sum_eqAtF (r.take (h - 5)); rwa [htl] at this
      rw [hs, one_mul]
    rw [Finset.sum_congr rfl hu, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [htail] at htot
  set T := eqAtF (r.drop (h - 5)) 29 + eqAtF (r.drop (h - 5)) 30 + eqAtF (r.drop (h - 5)) 31
  have h2 : T + T = 0 := CharTwo.add_self_eq_zero T
  unfold activeMask29
  linear_combination htot - h2

/-- A sum over the 6 active segments and `29 * 2^(h-5)` active rows in `2 ^ (h + 3)` of a function of `m < 6`. -/
theorem sum_segmentB {h : ℕ} (hh : 5 ≤ h) {point : List F} (hpt : point.length = h + 3) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (h + 3)), (if activeZB h z then eqAtF point z * f (z / 2 ^ h) else 0) =
      activeMask29 ((point.take h).drop (h - 5)) * ∑ m ∈ range 6, eqAtF (point.drop h) m * f m := by
  have hsplit : point = point.take h ++ point.drop h := (List.take_append_drop h point).symm
  have htl : (point.take h).length = h := by simp [hpt]
  have h29 : 2 ^ h = 29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5) := two_pow_eq_29_add hh
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h),
    show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add]
  have hzero : ∑ m ∈ range 2, ∑ y ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + y) then
        eqAtF point (2 ^ h * (6 + m) + y) * f ((2 ^ h * (6 + m) + y) / 2 ^ h) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ h * (6 + m) + y) / 2 ^ h = 6 + m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    exact ite_eq_right (fun hc ↦ by have := hc.1; omega)
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hsplitSum : ∑ y ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) =
      (∑ y ∈ range (29 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) +
      (∑ y ∈ range (3 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + y)) then
          eqAtF point (2 ^ h * m + (29 * 2 ^ (h - 5) + y)) * f ((2 ^ h * m + (29 * 2 ^ (h - 5) + y)) / 2 ^ h)
        else 0) :=
    (congrArg (fun n ↦ ∑ y ∈ range n,
      if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0)
      h29).trans (Finset.sum_range_add _ _ _)
  rw [hsplitSum]
  have hhi : ∑ y ∈ range (3 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + y)) then
        eqAtF point (2 ^ h * m + (29 * 2 ^ (h - 5) + y)) * f ((2 ^ h * m + (29 * 2 ^ (h - 5) + y)) / 2 ^ h)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    have hmod : (2 ^ h * m + (29 * 2 ^ (h - 5) + y)) % 2 ^ h = 29 * 2 ^ (h - 5) + y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_right (fun hc ↦ by have := hc.2; omega)
  rw [hhi, add_zero]
  have h1 : ∀ y ∈ range (29 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) =
      eqAtF (point.take h) y * (eqAtF (point.drop h) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hylt : y < 2 ^ h := by omega
    have hd : (2 ^ h * m + y) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hylt, zero_add]
    have hmod : (2 ^ h * m + y) % 2 ^ h = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hylt]
    rw [ite_eq_left (show activeZB h (2 ^ h * m + y) from ⟨by omega, by omega⟩), hd]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take h), htl, hmod]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_eqAtF_active29 hh htl]

omit [CharP F 2] in
/-- The verifier's `iota` term for `D = 4, S = 6`, 29/32 rows (generalized in the round-constant sum `rc`). -/
def iotaGB (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  activeMask29 ((point.take h).drop (h - 5)) *
    sumF ((List.range 6).map fun segment ↦
      segments.getD segment 0 * rc (Lvm.keccakRC.getD (4 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 3) :
    iotaSB h step claim =
      activeMask29 ((claim.point.take h).drop (h - 5)) *
        ∑ m ∈ range 6, eqAtF (claim.point.drop h) m * iotaWF (layerRCB step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold iotaSB iotaGB
  dsimp only
  rw [sumF_map_range]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by omega), hsum, layerRCB, keccakRC_eqV]

/-! ## Instance + segment rounds (`h + 3` rounds) and `080` 9-round `(z, y)` local sumcheck -/

section LayerVars

variable (T : States) (h : ℕ) (w : List F)

/-- Linear-layer bit at `(z, j)` before `chi` (`0` for unused segments `m ≥ 6` or rows `x ≥ 7 * 2^(h-3)`). -/
def Shat0B (z j : ℕ) : F :=
  if activeZB h z then bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) else 0

noncomputable def ShatB (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z * Shat0B T h z j

noncomputable def gtB (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatB T h j c +
    (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c)

noncomputable def FPB (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3 - acc.length)), eqAtF (r.drop acc.length) z *
    gtB T h w (acc ++ bitsF z (h + 3 - acc.length))

theorem ShatB_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + 3)) :
    (ShatB T h j (bitsF z (h + 3)) : F) = Shat0B T h z j :=
  sum_eqAtF_bitsF hz _

theorem FPB_nil (r : List F) :
    FPB T h w r [] = ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
      eqAtF r z * ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j)
    else 0 := by
  rw [FPB]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtB]
  have hz' := Finset.mem_range.1 hz
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_left hm, bitF_chiB]
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
      simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_right hm, add_zero, mul_zero]), mul_zero]

omit [CharP F 2] in
theorem FPB_full (r acc : List F) (hr : r.length = h + 3) (ha : acc.length = h + 3) :
    FPB T h w r acc = gtB T h w acc := by
  rw [FPB, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatB (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatB T h j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtB (pre post : List F) : PolyLEF 2 fun x ↦ gtB T h w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatB T h pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatB T h pre post _))
    (polyLEF_ShatB T h pre post _)

omit [CharP F 2] in
theorem FPB_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = h + 3) :
    EqFamilyF (fun q acc ↦ FPB (Tq q) h w r acc) r 2 := by
  intro q acc hacc
  have hm : h + 3 - acc.length = (h + 3 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPB (Tq q) h w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtB (Tq q) h w (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))) := by
      intro x
      simp only [FPB, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtB (Tq q) h w (acc ++ x :: bitsF z (h + 3 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtB (Tq q) h w acc _) _
  · simp only [FPB, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ### `080` 9-round `(z, y)` local sumcheck (`x ∈ {0..4}` unsummed, `u = 64 * y + z < 320 < 2^9`) -/

/-- Column `x < 5` weight at 9-bit `(z, y)` point `p` (`z = u % 64`, `y = u / 64 < 5`). -/
def Wt9F (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * w.getD (64 * (x + 5 * (u / 64)) + u % 64) 0

/-- Column `x < 5` state evaluation at `(z, y)` point `p` and `(instance, seg)` point `c`. -/
noncomputable def TkB9 (c : List F) (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * ShatB T h (64 * (x + 5 * (u / 64)) + u % 64) c

/-- The 9-round degree-3 local sumcheck integrand summed over the 5 columns `x < 5`. -/
noncomputable def phiB9 (c p : List F) : F :=
  ∑ x ∈ range 5, Wt9F w x p *
    (TkB9 T h c x p + (1 + TkB9 T h c ((x + 1) % 5) p) * TkB9 T h c ((x + 2) % 5) p)

/-- The 9-round local sumcheck family (`FXB9`). -/
noncomputable def FXB9 (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (9 - acc.length)), phiB9 T h w c (acc ++ bitsF u (9 - acc.length))

private theorem sum320_bitsF {u : ℕ} (hu : u < 512) (f : ℕ → F) :
    ∑ v ∈ range 320, eqAtF (bitsF u 9) v * f v = if u < 320 then f u else 0 := by
  have h512 := sum_eqAtF_bitsF (F := F) (m := 9) (by omega : u < 2 ^ 9) (fun v ↦ if v < 320 then f v else 0)
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add] at h512
  have hrest : ∑ v ∈ range 192, eqAtF (bitsF u 9) (320 + v) * (if 320 + v < 320 then f (320 + v) else 0) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [ite_eq_right (by omega), mul_zero]
  rw [hrest, add_zero] at h512
  rw [← h512]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [ite_eq_left (Finset.mem_range.1 hv)]

private theorem kAlong_xy {x y z k : ℕ} (hx : x < 5) (_hy : y < 5) (hz : z < 64) :
    kAlong (64 * (x + 5 * y) + z) k = 64 * ((x + k) % 5 + 5 * y) + z := by
  show 64 * (((64 * (x + 5 * y) + z) / 64 % 5 + k) % 5 + 5 * ((64 * (x + 5 * y) + z) / 64 / 5)) +
      (64 * (x + 5 * y) + z) % 64 = _
  have hdiv : (64 * (x + 5 * y) + z) / 64 = x + 5 * y := by omega
  have hmod : (64 * (x + 5 * y) + z) % 64 = z := by omega
  have hx5 : (x + 5 * y) % 5 = x := by omega
  have hy5 : (x + 5 * y) / 5 = y := by omega
  rw [hdiv, hmod, hx5, hy5]

theorem FXB9_nil (c : List F) (scale : F) : FXB9 T h w c scale [] = scale * gtB T h w c := by
  unfold FXB9
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ r ∈ range 192, phiB9 T h w c (bitsF (320 + r) 9) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Wt9F, sum320_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero]
  have h320 : ∑ u ∈ range 320, phiB9 T h w c (bitsF u 9) =
      ∑ u ∈ range 320, ∑ x ∈ range 5,
        let j := 64 * (x + 5 * (u / 64)) + u % 64
        w.getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.1 hu
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hy' : u / 64 < 5 := by omega
    have hz' : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
    simp only [Wt9F, TkB9, sum320_bitsF (show u < 512 by omega), hu', ite_true]
    rw [kAlong_xy hx' hy' hz', kAlong_xy hx' hy' hz']
  rw [h320, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  -- Reindex `y < 5, z < 64, x < 5` to `j = 64 * (x + 5 * y) + z < 1600`.
  have hgt : gtB T h w c = ∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
      let j := 64 * (x + 5 * y) + z
      w.getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    unfold gtB
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Nat.add_comm x (5 * y)]
  rw [hgt]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hd : (64 * y + z) / 64 = y := by omega
  have hm : (64 * y + z) % 64 = z := by omega
  simp only [hd, hm]

omit [CharP F 2] in
theorem FXB9_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 9) :
    FXB9 T h w c scale acc = scale * phiB9 T h w c acc := by
  rw [FXB9, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB9 (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiB9 T h w c (pre ++ x :: post) := by
  unfold phiB9 Wt9F TkB9
  refine PolyLEF.sum _ fun col _ ↦ ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXB9_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXB9 (Tq q) h w c scale acc) 3 9 := by
  intro q acc hacc
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXB9 (Tq q) h w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          phiB9 (Tq q) h w c (acc ++ x :: bitsF u (9 - (acc.length + 1))) := by
      intro x
      simp only [FXB9, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      phiB9 (Tq q) h w c (acc ++ x :: bitsF u (9 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiB9 (Tq q) h w c acc _) scale
  · simp only [FXB9, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- Next-layer batched weights for `080` 9-round `(z, y)` local sumcheck:
`batchWF9 p beta [64*(x + 5*y) + z] = eqAtF p (64*y + z) * beta ^ x`. -/
def batchWF9 (p : List F) (beta : F) : List F :=
  let eqP := eqKernelF p
  (List.range 1600).map fun j ↦ eqP.getD (64 * (j / 64 / 5) + j % 64) 0 * beta ^ (j / 64 % 5)

omit [CharP F 2] in
theorem batchWF9_length (p : List F) (beta : F) : (batchWF9 p beta).length = 1600 := by
  simp [batchWF9]

omit [CharP F 2] in
theorem batchWF9_getD (p : List F) (hp : p.length = 9) (beta : F) {j : ℕ} (hj : j < 1600) :
    (batchWF9 p beta).getD j 0 = eqAtF p (64 * (j / 64 / 5) + j % 64) * beta ^ (j / 64 % 5) := by
  have hu : 64 * (j / 64 / 5) + j % 64 < 2 ^ 9 := by omega
  unfold batchWF9
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, eqKernelF_getD, hp, ite_eq_left hu]

/-- Horner evaluation of the 5 column values `b_0..b_4` at `beta`: `Σ_{x<5} beta^x · b_x`. -/
def horner5 (beta : F) (t : List F) : F :=
  t.getD 0 0 + beta * (t.getD 1 0 + beta * (t.getD 2 0 + beta * (t.getD 3 0 + beta * t.getD 4 0)))

theorem batch_eqB9 (c p : List F) (hp : p.length = 9) (beta : F) :
    TkB9 T h c 0 p + beta * (TkB9 T h c 1 p + beta * (TkB9 T h c 2 p +
        beta * (TkB9 T h c 3 p + beta * TkB9 T h c 4 p))) =
      claimSumB T h c (linearTransposeF (batchWF9 p beta)) := by
  have hsum5 : TkB9 T h c 0 p + beta * (TkB9 T h c 1 p + beta * (TkB9 T h c 2 p +
      beta * (TkB9 T h c 3 p + beta * TkB9 T h c 4 p))) =
      ∑ x ∈ range 5, beta ^ x * TkB9 T h c x p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    ring
  have hcomb : ∑ x ∈ range 5, beta ^ x * TkB9 T h c x p =
      ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * ShatB T h j c := by
    symm
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    -- LHS: ∑ y < 5, ∑ x < 5, ∑ z < 64, ...
    conv_rhs =>
      arg 2; ext x
      rw [TkB9, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    conv_rhs => arg 2; ext x; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hz' := Finset.mem_range.1 hz
    have hj : 64 * (5 * y + x) + z < 1600 := by omega
    rw [batchWF9_getD p hp beta hj]
    have h1 : (64 * (5 * y + x) + z) / 64 = 5 * y + x := by omega
    have h2 : (64 * (5 * y + x) + z) % 64 = z := by omega
    have h3 : (5 * y + x) / 5 = y := by omega
    have h4 : (5 * y + x) % 5 = x := by omega
    have h5 : (64 * y + z) / 64 = y := by omega
    have h6 : (64 * y + z) % 64 = z := by omega
    rw [h1, h2, h3, h4, h5, h6, Nat.add_comm (5 * y) x]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * ShatB T h j c =
      ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
        eqAtF c z * ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j)
      else 0 := by
    simp only [ShatB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold Shat0B
    split_ifs with hm
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hsum5, hcomb, step1, claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · exact congrArg (HMul.hMul _) (transpose_bitsF _ _)
  · rfl

/-! ### Layer-0 9-round `(z, y)` Gruen family (`firstWeightsXYF`, `phiB0`, `FXB0`) -/

/-- Layer-0 position weights indexed by `(r_x:3, r_y:3)`:
lane `l = x + 5*y` gets `eq(r_x, x) · eq(r_y, y) · x^z`. -/
def firstWeightsXYF {F : Type} [Field F] [Algebra K F] (rx ry : List F) : List F :=
  (List.range keccakBits).map fun j ↦
    eqAtF rx ((j / 64) % 5) * eqAtF ry ((j / 64) / 5) * nF (2 ^ (j % 64))

omit [CharP F 2] in
theorem sum_firstWeightsXYK {F : Type} [Field F] [Algebra K F] (rx ry : List F) (a : KeccakState) :
    ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 * bitF (sbit a j) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * kF (laneWord a l) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulK]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [laneWord, kF_ofLaneK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hj : 64 * l + z < 1600 := by omega
  rw [firstWeightsXYF, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some,
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega, sbit_lane a l hz']
  ring

/-- Layer-0 9-round `(z, y)` Gruen inner integrand (degree 2 in `(z, y)`). -/
noncomputable def phiB0 (rx c p : List F) : F :=
  ∑ x ∈ range 5, eqAtF rx x *
    (TkB9 T h c x p + (1 + TkB9 T h c ((x + 1) % 5) p) * TkB9 T h c ((x + 2) % 5) p)

/-- Layer-0 9-round `(z, y)` Gruen equality family at `r = rhoPowF ++ ry`. -/
noncomputable def FXB0 [Algebra K F] (rx c ry acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)),
    eqAtF ((rhoPowF ++ ry).drop acc.length) u * phiB0 T h rx c (acc ++ bitsF u (9 - acc.length))

theorem FXB0_nil [Algebra K F] (rx c ry : List F) :
    cPowF * FXB0 T h rx c ry [] = gtB T h (firstWeightsXYF rx ry) c := by
  unfold FXB0
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append]
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ t ∈ range 192,
      eqAtF (rhoPowF ++ ry) (320 + t) * phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    have hphi : phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [TkB9, sum320_bitsF (show 320 + t < 512 by omega), ite_eq_right (by omega : ¬ 320 + t < 320)]
      ring
    rw [hphi, mul_zero]
  rw [hrest, add_zero, Finset.mul_sum, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  have hgt : gtB T h (firstWeightsXYF rx ry) c = ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5,
      let j := 64 * (x + 5 * y) + z
      (firstWeightsXYF rx ry).getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    unfold gtB
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Nat.add_comm x (5 * y)]
  rw [hgt]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hz' := Finset.mem_range.1 hz
  have hu : 64 * y + z < 320 := by omega
  unfold phiB0
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  have hj : 64 * (x + 5 * y) + z < 1600 := by omega
  have hwt : (firstWeightsXYF rx ry).getD (64 * (x + 5 * y) + z) 0 =
      cPowF * eqAtF (rhoPowF ++ ry) (64 * y + z) * eqAtF rx x := by
    rw [firstWeightsXYF, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by simpa [keccakBits] using hj)]
    simp only [Option.map_some, Option.getD_some,
      show (64 * (x + 5 * y) + z) / 64 = x + 5 * y by omega,
      show (64 * (x + 5 * y) + z) % 64 = z by omega,
      show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]
    rw [eqAtF_append, rhoPowF_length, show 2 ^ 6 = 64 from rfl,
        show (64 * y + z) / 64 = y by omega, eqAtF_mod rhoPowF, rhoPowF_length,
        show 2 ^ 6 = 64 from rfl, show (64 * y + z) % 64 = z by omega,
        ← cPowF_mul_eqAtF hz']
    ring
  simp only [TkB9, sum320_bitsF (show 64 * y + z < 512 by omega), hu, ite_true,
    show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
    kAlong_xy hx' hy' hz', hwt]
  ring

theorem FXB0_nil_inv [Algebra K F] (rx c ry : List F) :
    FXB0 T h rx c ry [] = gtB T h (firstWeightsXYF rx ry) c * cPowInvF := by
  rw [← FXB0_nil T h rx c ry]
  calc FXB0 T h rx c ry [] = 1 * FXB0 T h rx c ry [] := (one_mul _).symm
    _ = (cPowF * cPowInvF) * FXB0 T h rx c ry [] := by rw [cPowF_mul_inv]
    _ = cPowF * FXB0 T h rx c ry [] * cPowInvF := by ring

omit [CharP F 2] in
theorem FXB0_full [Algebra K F] (rx c ry acc : List F) (hry : ry.length = 3) (ha : acc.length = 9) :
    FXB0 T h rx c ry acc = phiB0 T h rx c acc := by
  rw [FXB0, ha, Nat.sub_self, List.drop_eq_nil_of_le (by simp [rhoPowF_length, hry])]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB0 (rx c pre post : List F) :
    PolyLEF 2 fun t ↦ phiB0 T h rx c (pre ++ t :: post) := by
  unfold phiB0 TkB9
  refine PolyLEF.sum _ fun col _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXB0_eqFamily {β : Type} [Algebra K F] (Tq : β → States) (rx c ry : List F)
    (hry : ry.length = 3) :
    EqFamilyF (fun q acc ↦ FXB0 (Tq q) h rx c ry acc) (rhoPowF ++ ry) 2 := by
  intro q acc hacc
  have hrlen : (rhoPowF (F := F) ++ ry).length = 9 := by simp [rhoPowF_length, hry]
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  have hdrop : (rhoPowF ++ ry).drop acc.length =
      (rhoPowF ++ ry)[acc.length] :: (rhoPowF ++ ry).drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ t, FXB0 (Tq q) h rx c ry (acc ++ [t]) =
        ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          eqAtF ((rhoPowF ++ ry).drop (acc.length + 1)) u *
            phiB0 (Tq q) h rx c (acc ++ t :: bitsF u (9 - (acc.length + 1))) := by
      intro t
      simp only [FXB0, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun t ↦ ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      eqAtF ((rhoPowF ++ ry).drop (acc.length + 1)) u *
        phiB0 (Tq q) h rx c (acc ++ t :: bitsF u (9 - (acc.length + 1)))) ?_ fun t ↦ (e t).symm
    exact PolyLEF.sum _ fun u _ ↦ PolyLEF.const_mul (polyLEF_phiB0 (Tq q) h rx c acc _) _
  · simp only [FXB0, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by omega
    have h2 : (2 * u + 1) % 2 = 1 := by omega
    have h3 : 2 * u / 2 = u := by omega
    have h4 : (2 * u + 1) / 2 = u := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

end LayerVars

/-- The claim's sum after the round: `FPB` at `[]` plus `iota` over the 6 segments and 29/32 rows. -/
theorem claimSumB_round (T : States) (step h : ℕ) (hh : 5 ≤ h) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (afterRoundB T step) h point w =
      FPB T h w point [] +
        activeMask29 ((point.take h).drop (h - 5)) *
          ∑ m ∈ range 6, eqAtF (point.drop h) m * iotaWF (layerRCB step m) w := by
  have hb : ∀ z j, (bitF (afterRoundB T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCB step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundB, roundB, bitF_xor]
  rw [claimSumB, FPB_nil, ← sum_segmentB hh hpt (fun m ↦ iotaWF (layerRCB step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hb, mul_add]
  · simp

end FieldAlg

/-! ## Checks at `E2` and the first claim (`D = 4, S = 6`) -/

theorem claimTrueB_of_iota (T : States) (step h : ℕ) (hh : 5 ≤ h) (claim : KClaim E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB h step claim = FPB T h claim.weights claim.point []) :
    ClaimTrueB (afterRoundB T step) h claim := by
  rw [ClaimTrueB, claimSumB_round T step h hh _ _ hpt, ← iota_eqSB h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- The 5-column `chi` check polynomial `Σ_{x<5} W_x · (t_x + (1 + t_{(x+1)%5}) · t_{(x+2)%5})`. -/
def chiCheck9 {F : Type} [Field F] (W : ℕ → F) (t : List F) : F :=
  ∑ x ∈ range 5, W x * (t.getD x 0 + (1 + t.getD ((x + 1) % 5) 0) * t.getD ((x + 2) % 5) 0)

theorem final_checkBN9W (T : States) (h : ℕ) (W : ℕ → E2) (c L : List E2) (value : E2) (t : List E2)
    (ht : ∀ x < 5, t.getD x 0 = TkB9 T h c x L)
    (hc : chiCheck9 W t = value) :
    value = ∑ x ∈ range 5, W x *
      (TkB9 T h c x L + (1 + TkB9 T h c ((x + 1) % 5) L) * TkB9 T h c ((x + 2) % 5) L) := by
  rw [← hc, chiCheck9]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [ht x hx', ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)), ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))]

theorem final_checkBN9 (T : States) (h : ℕ) (w c L : List E2) (value : E2) (t : List E2)
    (ht : ∀ x < 5, t.getD x 0 = TkB9 T h c x L)
    (hc : chiCheck9 (fun x ↦ Wt9F w x L) t = value) :
    value = 1 * phiB9 T h w c L := by
  rw [one_mul]
  exact final_checkBN9W T h (fun x ↦ Wt9F w x L) c L value t ht hc

/-- The unpacked first claim for `D = 4, S = 6` with `(r_x:3, r_y:3)` start coordinates and unified `c_tot`. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment rx ry : List F)
    (committed : F) : KClaim F :=
  ⟨committed, [], inst ++ segment, firstWeightsXYF rx ry⟩

theorem firstClaimB_shape {h : ℕ} {inst segment rx ry : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 3) :
    ClaimShapeB h (firstClaimB inst segment rx ry committed) := by
  simp only [ClaimShapeB, firstClaimB]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsXYF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (hh : 5 ≤ h) (I : ℕ → ℕ → KeccakState) {inst segment rx ry : List F}
    (hi : inst.length = h) (committed : F) :
    claimSumB (statesOfB I 0) h
        (firstClaimB inst segment rx ry committed).point
        (firstClaimB inst segment rx ry committed).weights =
      ∑ m ∈ range 6, eqAtF segment m * ∑ l ∈ range 25,
        (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK29 h inst (fun x ↦ laneWord (segStateB I m 4 x) l) := by
  have h29 : 2 ^ h = 29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5) := two_pow_eq_29_add hh
  simp only [firstClaimB, claimSumB]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h),
    show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add]
  have hzero : ∑ m ∈ range 2, ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + x) then
        eqAtF (inst ++ segment) (2 ^ h * (6 + m) + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * (6 + m) + x) / 2 ^ h) ((2 ^ h * (6 + m) + x) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * (6 + m) + x) / 2 ^ h = 6 + m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    exact ite_eq_right (fun hc ↦ by have := hc.1; omega)
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hsplitSum : ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      (∑ x ∈ range (29 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + x) then
          eqAtF (inst ++ segment) (2 ^ h * m + x) *
            ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
              bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
        else 0) +
      (∑ x ∈ range (3 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) then
          eqAtF (inst ++ segment) (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) *
            ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
              bitF (statesOfB I 0 ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) / 2 ^ h)
                ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h) j)
        else 0) :=
    (congrArg (fun n ↦ ∑ x ∈ range n,
      if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) h29).trans (Finset.sum_range_add _ _ _)
  rw [hsplitSum]
  have hhi : ∑ x ∈ range (3 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) then
        eqAtF (inst ++ segment) (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) / 2 ^ h)
              ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hmod : (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h = 29 * 2 ^ (h - 5) + x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_right (fun hc ↦ by have := hc.2; omega)
  rw [hhi, add_zero]
  have h1 : ∀ x ∈ range (29 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          kF (laneWord (segStateB I m 4 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hxlt : x < 2 ^ h := by omega
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hxlt, zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [ite_eq_left (show activeZB h (2 ^ h * m + x) from ⟨by omega, by omega⟩), hd, hmod,
      eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 * bitF (statesOfB I 0 m x j) =
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * kF (laneWord (segStateB I m 4 x) l) :=
      sum_firstWeightsXYK rx ry (segStateB I m 4 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK29, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## `MITM-TOP` 2-round meet-in-the-middle top layer (`L(χ(L(s₂)) ⊕ RC₁) = χ⁻¹(s₄ ⊕ RC₀)`) -/

section MitmTop

/-- Exact ANF inverse of Keccak's 5-bit row `χ` map (`χ⁻¹(y)_x = y_x ⊕ (1⊕y_{x+1})(y_{x+2} ⊕ (1⊕y_{x+3})y_{x+4})`). -/
def chiInvB (b : ℕ → Bool) (j : ℕ) : Bool :=
  b j ^^ (!(b (kAlong j 1)) && (b (kAlong j 2) ^^ (!(b (kAlong j 3)) && b (kAlong j 4))))

private theorem chiB_chiInvB_bool (a0 a1 a2 a3 a4 : Bool) :
    let y0 := a0 ^^ (!a1 && (a2 ^^ (!a3 && a4)))
    let y1 := a1 ^^ (!a2 && (a3 ^^ (!a4 && a0)))
    let y2 := a2 ^^ (!a3 && (a4 ^^ (!a0 && a1)))
    (y0 ^^ (!y1 && y2)) = a0 := by
  decide +revert

private theorem kAlong_add (j a b : ℕ) : kAlong (kAlong j a) b = kAlong j ((a + b) % 5) := by
  unfold LeanVM.Protocol.Verifier.keccakAlong
  dsimp only
  have hdiv : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5) := by omega
  have hmod : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have h5d : ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) / 5 = j / 64 / 5 := by omega
  have h5m : ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) % 5 = (j / 64 % 5 + a) % 5 := by omega
  rw [hdiv, hmod, h5d, h5m]
  congr 2; congr 1
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]

private theorem kAlong_zero_all (j : ℕ) : kAlong j 0 = j := by
  unfold LeanVM.Protocol.Verifier.keccakAlong
  dsimp only
  omega

theorem chiB_chiInvB (b : ℕ → Bool) (j : ℕ) : chiB (chiInvB b) j = b j := by
  unfold chiB chiInvB
  simp only [kAlong_add, Nat.reduceAdd, Nat.reduceMod, kAlong_zero_all]
  exact chiB_chiInvB_bool (b j) (b (kAlong j 1)) (b (kAlong j 2)) (b (kAlong j 3)) (b (kAlong j 4))

/-- Top state XORed with the final round's constant `RC_{4m+3}` (`step = 0`). -/
def topXorRc (S : States) : States :=
  fun m x j ↦ S m x j ^^ iotaB (layerRCB 0 m) j

/-- Grind for the 28-coordinate `MITM-TOP` start group (`G(6) D(27)`, `28 / 2^134 = 14 / 2^133 ≤ εS`). -/
abbrev gMitmStartB : ℕ := 6

/-- The 5-column `χ⁻¹` check polynomial `Σ_{x<5} W_x · (u_x + (1 + u_{x+1})·(u_{x+2} + (1 + u_{x+3})·u_{x+4}))`. -/
def chiInvCheck9 {F : Type} [Field F] (W : ℕ → F) (u : List F) : F :=
  ∑ x ∈ range 5, W x *
    (u.getD x 0 + (1 + u.getD ((x + 1) % 5) 0) *
      (u.getD ((x + 2) % 5) 0 + (1 + u.getD ((x + 3) % 5) 0) * u.getD ((x + 4) % 5) 0))

/-- Outer 1600-bit query weight for `MITM-TOP`: `eq(r_zy, 64*y + z) * eq(r_c, x)` at bit `j = 64*(x + 5*y) + z`. -/
def mitmOutWt {F : Type} [Field F] (rzy rc : List F) : List F :=
  (List.range keccakBits).map fun j ↦
    eqAtF rzy (64 * (j / 64 / 5) + j % 64) * eqAtF rc (j / 64 % 5)

theorem mitmOutWt_length {F : Type} [Field F] (rzy rc : List F) : (mitmOutWt rzy rc).length = 1600 := by
  simp [mitmOutWt, keccakBits]

theorem mitmOutWt_getD {F : Type} [Field F] (rzy rc : List F) {j : ℕ} (hj : j < 1600) :
    (mitmOutWt rzy rc).getD j 0 = eqAtF rzy (64 * (j / 64 / 5) + j % 64) * eqAtF rc (j / 64 % 5) := by
  unfold mitmOutWt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa [keccakBits] using hj)]
  simp

section MitmField

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiInvB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiInvB b j) : F) =
      bitF (b j) + (1 + bitF (b (kAlong j 1))) *
        (bitF (b (kAlong j 2)) + (1 + bitF (b (kAlong j 3))) * bitF (b (kAlong j 4))) := by
  unfold chiInvB
  cases b j <;> cases b (kAlong j 1) <;> cases b (kAlong j 2) <;>
    cases b (kAlong j 3) <;> cases b (kAlong j 4) <;>
    simp [bitF, CharTwo.add_self_eq_zero]

/-- Raw (no `Lb`) active bit at `(z, j)` (`0` for unused segments `m ≥ 6` or rows `x ≥ 7 * 2^(h-3)`). -/
def Rhat0B (S : States) (h z j : ℕ) : F :=
  if activeZB h z then bitF (S (z / 2 ^ h) (z % 2 ^ h) j) else 0

noncomputable def RhatB (S : States) (h j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z * Rhat0B S h z j

theorem RhatB_bitsF (S : States) (h j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + 3)) :
    (RhatB S h j (bitsF z (h + 3)) : F) = Rhat0B S h z j :=
  sum_eqAtF_bitsF hz _

/-- Column `x < 5` raw state evaluation at 9-bit `(z, y)` point `p` and `(instance, seg)` point `c`. -/
noncomputable def RkB9 (S : States) (h : ℕ) (c : List F) (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * RhatB S h (64 * (x + 5 * (u / 64)) + u % 64) c

/-- Inner `(x, m)`-summed `MITM-TOP` polynomial at `(instance, seg)` point `c` (degree 3 in each coordinate of `c`). -/
noncomputable def gtMitm (T S : States) (h : ℕ) (wFwd rzy rc c : List F) : F :=
  gtB T h wFwd c +
    ∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 *
      (RhatB S h j c + (1 + RhatB S h (kAlong j 1) c) *
        (RhatB S h (kAlong j 2) c + (1 + RhatB S h (kAlong j 3) c) * RhatB S h (kAlong j 4) c))

/-- Outer `h + 3` `(x, m)` equality-mode sumcheck family for `MITM-TOP` (degree 3). -/
noncomputable def FPMitm (T S : States) (h : ℕ) (wFwd rzy rc r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3 - acc.length)), eqAtF (r.drop acc.length) z *
    gtMitm T S h wFwd rzy rc (acc ++ bitsF z (h + 3 - acc.length))

theorem FPMitm_nil (T S : States) (h : ℕ) (wFwd rzy rc r : List F) :
    FPMitm T S h wFwd rzy rc r [] =
      ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
        eqAtF r z * (
          (∑ j ∈ range 1600, wFwd.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j)) +
          (∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 * bitF (chiInvB (S (z / 2 ^ h) (z % 2 ^ h)) j)))
      else 0 := by
  rw [FPMitm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtMitm, gtB]
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_left hm, bitF_chiB])
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [RhatB_bitsF S h _ hz', Rhat0B, ite_eq_left hm, bitF_chiInvB]))
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
        simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_right hm, add_zero, mul_zero]),
      Finset.sum_eq_zero (fun j _ ↦ by
        simp only [RhatB_bitsF S h _ hz', Rhat0B, ite_eq_right hm, add_zero, mul_zero]),
      add_zero, mul_zero]

omit [CharP F 2] in
theorem FPMitm_full (T S : States) (h : ℕ) (wFwd rzy rc r acc : List F)
    (hr : r.length = h + 3) (ha : acc.length = h + 3) :
    FPMitm T S h wFwd rzy rc r acc = gtMitm T S h wFwd rzy rc acc := by
  rw [FPMitm, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_gtMitm (T S : States) (h : ℕ) (wFwd rzy rc pre post : List F) :
    PolyLEF 3 fun x ↦ gtMitm T S h wFwd rzy rc (pre ++ x :: post) := by
  unfold gtMitm
  refine PolyLEF.add ((polyLEF_gtB T h wFwd pre post).mono (by norm_num)) ?_
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  have hR : ∀ j', PolyLEF 1 fun x ↦ RhatB S h j' (pre ++ x :: post) :=
    fun j' ↦ polyLEF_mle pre post _ _
  refine PolyLEF.add ((hR j).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (PolyLEF.add (PolyLEF.const 1 _) (hR _)) ?_
  refine PolyLEF.add ((hR _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (hR _)) (hR _)

omit [CharP F 2] in
theorem FPMitm_eqFamily {β : Type} (Tq Sq : β → States) (h : ℕ) (wFwd rzy rc r : List F)
    (hr : r.length = h + 3) :
    EqFamilyF (fun q acc ↦ FPMitm (Tq q) (Sq q) h wFwd rzy rc r acc) r 3 := by
  intro q acc hacc
  have hm : h + 3 - acc.length = (h + 3 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPMitm (Tq q) (Sq q) h wFwd rzy rc r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
          eqAtF (r.drop (acc.length + 1)) z *
            gtMitm (Tq q) (Sq q) h wFwd rzy rc (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))) := by
      intro x
      simp only [FPMitm, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtMitm (Tq q) (Sq q) h wFwd rzy rc (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))))
      ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtMitm (Tq q) (Sq q) h wFwd rzy rc acc _) _
  · simp only [FPMitm, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc, List.singleton_append]
    ring

/-- Multilinear equality polynomial `∏_i (a_i b_i + (1 + a_i)(1 + b_i))` over any field `F`. -/
def eqPtPoly {F : Type} [Field F] (a b : List F) : F :=
  (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) a b).prod

/-- Inner 9-round `(z, y)` `MITM-TOP` integrand at `(instance, seg)` point `c` and `(z, y)` point `p` (degree 4). -/
noncomputable def phiMitm (T S : States) (h : ℕ) (wFwd rzy rc c p : List F) : F :=
  phiB9 T h wFwd c p +
    eqPtPoly rzy p * ∑ x ∈ range 5, eqAtF rc x *
      (RkB9 S h c x p + (1 + RkB9 S h c ((x + 1) % 5) p) *
        (RkB9 S h c ((x + 2) % 5) p + (1 + RkB9 S h c ((x + 3) % 5) p) * RkB9 S h c ((x + 4) % 5) p))

/-- Inner 9-round `(z, y)` plain sumcheck family for `MITM-TOP` (degree 4). -/
noncomputable def FXMitm (T S : States) (h : ℕ) (wFwd rzy rc c acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)), phiMitm T S h wFwd rzy rc c (acc ++ bitsF u (9 - acc.length))

private theorem eqPtPoly_bitsF_eq {a : List F} : ∀ (u : ℕ), eqPtPoly a (bitsF u a.length) = eqAtF a u := by
  induction a with
  | nil => intro u; simp [eqPtPoly, bitsF, eqAtF]
  | cons r rs ih =>
    intro u
    rw [List.length_cons, bitsF, eqPtPoly, List.zipWith_cons_cons, List.prod_cons, ← eqPtPoly, ih (u / 2), eqAtF_succ]
    congr 1
    by_cases hu : u % 2 = 1
    · simp only [hu, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero]
    · simp only [hu, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]

theorem FXMitm_nil (T S : States) (h : ℕ) (wFwd rzy rc c : List F) (hrzy : rzy.length = 9) :
    FXMitm T S h wFwd rzy rc c [] = gtMitm T S h wFwd rzy rc c := by
  rw [FXMitm, gtMitm]
  simp only [List.length_nil, Nat.sub_zero, List.nil_append, phiMitm, Finset.sum_add_distrib]
  have h1 : ∑ u ∈ range (2 ^ 9), phiB9 T h wFwd c (bitsF u 9) = gtB T h wFwd c := by
    have := FXB9_nil T h wFwd c (1 : F)
    simpa [FXB9] using this
  rw [h1]
  refine congrArg (HAdd.hAdd _) ?_
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ r ∈ range 192, eqPtPoly rzy (bitsF (320 + r) 9) * ∑ x ∈ range 5, eqAtF rc x *
      (RkB9 S h c x (bitsF (320 + r) 9) +
        (1 + RkB9 S h c ((x + 1) % 5) (bitsF (320 + r) 9)) *
          (RkB9 S h c ((x + 2) % 5) (bitsF (320 + r) 9) +
            (1 + RkB9 S h c ((x + 3) % 5) (bitsF (320 + r) 9)) *
              RkB9 S h c ((x + 4) % 5) (bitsF (320 + r) 9))) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    have h0 : ∀ x, RkB9 S h c x (bitsF (320 + r) 9) = 0 := fun x ↦ by
      rw [RkB9, sum320_bitsF (by omega), ite_eq_right (by omega)]
    simp [h0]
  rw [hrest, add_zero]
  have h320 : ∑ u ∈ range 320, eqPtPoly rzy (bitsF u 9) * ∑ x ∈ range 5, eqAtF rc x *
        (RkB9 S h c x (bitsF u 9) +
          (1 + RkB9 S h c ((x + 1) % 5) (bitsF u 9)) *
            (RkB9 S h c ((x + 2) % 5) (bitsF u 9) +
              (1 + RkB9 S h c ((x + 3) % 5) (bitsF u 9)) * RkB9 S h c ((x + 4) % 5) (bitsF u 9))) =
      ∑ u ∈ range 320, ∑ x ∈ range 5,
        let j := 64 * (x + 5 * (u / 64)) + u % 64
        (mitmOutWt rzy rc).getD j 0 *
          (RhatB S h j c + (1 + RhatB S h (kAlong j 1) c) *
            (RhatB S h (kAlong j 2) c + (1 + RhatB S h (kAlong j 3) c) * RhatB S h (kAlong j 4) c)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.1 hu
    have hy' : u / 64 < 5 := by omega
    have hz' : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hj : 64 * (x + 5 * (u / 64)) + u % 64 < 1600 := by omega
    have heq : eqPtPoly rzy (bitsF u 9) = eqAtF rzy u := by
      have := eqPtPoly_bitsF_eq (a := rzy) u; rwa [hrzy] at this
    dsimp only
    rw [mitmOutWt_getD rzy rc hj, heq,
      show (64 * (x + 5 * (u / 64)) + u % 64) / 64 = x + 5 * (u / 64) by omega,
      show (64 * (x + 5 * (u / 64)) + u % 64) % 64 = u % 64 by omega,
      show (x + 5 * (u / 64)) / 5 = u / 64 by omega,
      show (x + 5 * (u / 64)) % 5 = x by omega,
      show 64 * (u / 64) + u % 64 = u by omega]
    simp only [RkB9, sum320_bitsF (show u < 512 by omega), hu', ite_true,
      kAlong_xy hx' hy' hz']
    ring
  rw [h320, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  symm
  rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
    show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega, Nat.add_comm x (5 * y)]

omit [CharP F 2] in
theorem FXMitm_full (T S : States) (h : ℕ) (wFwd rzy rc c acc : List F) (ha : acc.length = 9) :
    FXMitm T S h wFwd rzy rc c acc = phiMitm T S h wFwd rzy rc c acc := by
  rw [FXMitm, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
private theorem polyLEF_eqPtPoly : ∀ (r pre post : List F),
    PolyLEF 1 fun x ↦ eqPtPoly r (pre ++ x :: post)
  | [], _, _ => by simp only [eqPtPoly, List.zipWith_nil_left, List.prod_nil]; exact PolyLEF.const 1 1
  | a :: rs, [], post => by
    refine PolyLEF.congr (f := fun x ↦ eqPtPoly rs post * (a * x + (1 + a) * (1 + x)))
      (PolyLEF.const_mul (PolyLEF.add (PolyLEF.const_mul PolyLEF.id a)
        (PolyLEF.const_mul (PolyLEF.add (PolyLEF.const 1 1) PolyLEF.id) (1 + a))) _)
      fun x ↦ by simp only [List.nil_append, eqPtPoly, List.zipWith_cons_cons, List.prod_cons]; ring
  | a :: rs, b :: pre, post => by
    refine PolyLEF.congr (f := fun x ↦ (a * b + (1 + a) * (1 + b)) * eqPtPoly rs (pre ++ x :: post))
      (PolyLEF.const_mul (polyLEF_eqPtPoly rs pre post) _)
      fun x ↦ by simp only [List.cons_append, eqPtPoly, List.zipWith_cons_cons, List.prod_cons]

omit [CharP F 2] in
theorem polyLEF_phiMitm (T S : States) (h : ℕ) (wFwd rzy rc c pre post : List F) :
    PolyLEF 4 fun x ↦ phiMitm T S h wFwd rzy rc c (pre ++ x :: post) := by
  unfold phiMitm
  refine PolyLEF.add ((polyLEF_phiB9 T h wFwd c pre post).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 3) (polyLEF_eqPtPoly rzy pre post) ?_
  refine PolyLEF.sum _ fun col _ ↦ PolyLEF.const_mul ?_ _
  have hR : ∀ col', PolyLEF 1 fun x ↦ RkB9 S h c col' (pre ++ x :: post) :=
    fun col' ↦ polyLEF_mle pre post _ _
  refine PolyLEF.add ((hR col).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (PolyLEF.add (PolyLEF.const 1 _) (hR _)) ?_
  refine PolyLEF.add ((hR _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (hR _)) (hR _)

omit [CharP F 2] in
theorem FXMitm_plainFamily {β : Type} (Tq Sq : β → States) (h : ℕ) (wFwd rzy rc c : List F) :
    PlainFamilyF (fun q acc ↦ FXMitm (Tq q) (Sq q) h wFwd rzy rc c acc) 4 9 := by
  intro q acc hacc
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          phiMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ x :: bitsF u (9 - (acc.length + 1))) := by
      intro x
      simp only [FXMitm, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      phiMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ x :: bitsF u (9 - (acc.length + 1))))
      ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun u _ ↦ polyLEF_phiMitm (Tq q) (Sq q) h wFwd rzy rc c acc _
  · simp only [FXMitm, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem batch_eqB9_raw (S : States) (h : ℕ) (c p : List F) (hp : p.length = 9) (beta : F) :
    RkB9 S h c 0 p + beta * (RkB9 S h c 1 p + beta * (RkB9 S h c 2 p +
        beta * (RkB9 S h c 3 p + beta * RkB9 S h c 4 p))) =
      claimSumB S h c (batchWF9 p beta) := by
  have hsum5 : RkB9 S h c 0 p + beta * (RkB9 S h c 1 p + beta * (RkB9 S h c 2 p +
      beta * (RkB9 S h c 3 p + beta * RkB9 S h c 4 p))) =
      ∑ x ∈ range 5, beta ^ x * RkB9 S h c x p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    ring
  have hcomb : ∑ x ∈ range 5, beta ^ x * RkB9 S h c x p =
      ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * RhatB S h j c := by
    symm
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    conv_rhs =>
      arg 2; ext x
      rw [RkB9, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    conv_rhs => arg 2; ext x; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hz' := Finset.mem_range.1 hz
    have hj : 64 * (5 * y + x) + z < 1600 := by omega
    rw [batchWF9_getD p hp beta hj]
    rw [show (64 * (5 * y + x) + z) / 64 = 5 * y + x by omega,
      show (64 * (5 * y + x) + z) % 64 = z by omega,
      show (5 * y + x) / 5 = y by omega, show (5 * y + x) % 5 = x by omega,
      show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
      Nat.add_comm (5 * y) x]
    ring
  rw [hsum5, hcomb, claimSumB]
  simp only [RhatB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  unfold Rhat0B
  split_ifs with hm
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_eq_zero fun j _ ↦ by ring

theorem claimSumB_topXorRc (S : States) (h : ℕ) (hh : 5 ≤ h) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (topXorRc S) h point w =
      claimSumB S h point w +
        activeMask29 ((point.take h).drop (h - 5)) *
          ∑ m ∈ range 6, eqAtF (point.drop h) m * iotaWF (layerRCB 0 m) w := by
  rw [claimSumB, claimSumB, ← sum_segmentB hh hpt (fun m ↦ iotaWF (layerRCB 0 m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [topXorRc, bitF_xor, mul_add]
  · simp

theorem claimTrueB_topXorRc (S : States) (h : ℕ) (hh : 5 ≤ h) (val : E2) (pt w : List E2)
    (hpt : pt.length = h + 3) (hv : val = claimSumB (topXorRc S) h pt w) :
    ClaimTrueB S h ⟨val + iotaSB h 0 ⟨0, [], pt, w⟩, [], pt, w⟩ := by
  rw [ClaimTrueB]
  dsimp only
  rw [hv, claimSumB_topXorRc S h hh pt w hpt, iota_eqSB h 0 ⟨0, [], pt, w⟩ hpt,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem final_checkMitm (T S : States) (h : ℕ) (wFwd rzy rc c L : List E2) (value : E2)
    (tA tB : List E2)
    (hA : ∀ x < 5, tA.getD x 0 = TkB9 T h c x L)
    (hB : ∀ x < 5, tB.getD x 0 = RkB9 S h c x L)
    (hc : chiCheck9 (fun x ↦ Wt9F wFwd x L) tA +
          chiInvCheck9 (fun x ↦ eqPtPoly rzy L * eqAtF rc x) tB = value) :
    value = phiMitm T S h wFwd rzy rc c L := by
  rw [← hc, phiMitm, chiCheck9, chiInvCheck9, phiB9, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun x hx ↦ by
      have hx' := Finset.mem_range.1 hx
      rw [hA x hx', hA ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)),
        hA ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))])
    (Finset.sum_congr rfl fun x hx ↦ by
      have hx' := Finset.mem_range.1 hx
      rw [hB x hx', hB ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 2) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 3) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 4) % 5) (Nat.mod_lt _ (by norm_num))]
      ring)

end MitmField

end MitmTop

end Lvm6.KBB
end BroadLvm6KMultiShapeB
