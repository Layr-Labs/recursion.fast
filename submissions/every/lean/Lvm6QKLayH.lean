-- New for every H(0) (Δ5 C2): the circuit's H(0) tree layer (the node gadget of `K.layer6H`): its lanes, the
-- readout `W'`, the next lane weights `Y'`, the next value, the layer body and the 24 layers.
import Lvm6QKLay
import Lvm6QKClaimH
import Lvm6FormatH
import Lvm6HLane

/-!
# The H(0) tree layer in the circuit (DESIGN-D5 §1.1–1.2)

The leader's layer gadget (`layBody`, `layer6G`, `laysG`, `layers6G`, `Lvm6QKLay`) re-executes `layer6`; these
re-execute `K.layer6ShH` (`Lvm6KLayerH`) item for item on `P17H.layerTapeH κ`'s lanes, from and to an H(0) carried
claim (`ClaimCH`). Nothing of the leader's changes.

* **Lanes**: `lA lB lC` (the leader's: the prefix `E 47, G 6, κ − 4` eq rounds is the same), `lDH` (the three slot
  rounds), `lMH` (`m₀ m₁`), `lEH` (`β`), each by `layEnd` (`lay_layerH`).
* **`lfG z one Y pHi pz`**: the readout `W'` (`laneRead (eq pz) w`, `w = Lᵀ(eq(pHi) ⊗ Y)`) as 25 cells: `ltDotG`'s
  stages up to its per-lane forms, at the `z` rounds' point `pz`.
* **`hLaneWG z eL m₀ m₁ β κ W`**: `Lvm6HLane.hLaneW` as 25 cells (products and sums only).
* **`nextValueG z v_L m₀ m₁ β e₇`**: `nextValueH`, `v_L + β(m₀ + β(m₁ + e₇))`.
* **`layBodyH`**: `layBody`'s product check, `s`, `μ'`, the pack rounds; six count-4 `z` rounds (`sc4 6`), three
  count-3 slot rounds (`sc2 3`), then `eL = eq(p_L)`, `W'`, `Y'`, `v'`; the next claim `⟨v', μ', point, p_z, Y'⟩`.
  No check after the position stage (`layer6ShH` has none).
* **`layer6GH`**, **`laysGH`**, **`layers6GH`**: the layer gadget (`z`, `1`, `A = eq(pHi)`, `ltIotaG`), the layers at
  steps `steps`, and the tree's 24 layers: the leader's layer 0 on the `first` claim, `ltToLy`, then 23 H(0) layers.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-! ## Lanes -/

/-- The first slot round (after the six `z` rounds). -/
abbrev lDH (κ q : ℕ) : ℕ := layEnd (rep 6 (rnd 3 2)) (lC κ q)
/-- `m₀` (then `m₁` two lanes on). -/
abbrev lMH (κ q : ℕ) : ℕ := layEnd (rep 3 (rnd 2 2)) (lDH κ q)
/-- The nonce lane of `β`. -/
abbrev lEH (κ q : ℕ) : ℕ := layEnd [.E 2] (lMH κ q)

/-- **The H(0) layer's items** in the lanes' order. -/
theorem lay_layerH (κ : ℕ) : P17H.layerTapeH κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 6 (rnd 3 2) ++ (rep 3 (rnd 2 2) ++ ([.E 2] ++ [.G 2]))))) := by
  simp only [Lvm6.Shape.layerTapeH, List.append_assoc]
  rfl

/-! ## The readout, the lane weights and the next value -/

/-- **The readout `W'`** of a claim on `Lᵀ(eq(a) ⊗ B)` at the point `pz` (6 cells): lane `ℓ`'s
`Σ_z eq(pz, z) · w(64ℓ + z)`, `ltDotG`'s per-lane forms. -/
def lfG (z one : C2) (B a pz : List C2) : BM (List C2) :=
  g2EqTab z [one] (pz.take 3) >>= fun tbLo ↦ g2EqTab z [one] (pz.drop 3) >>= fun tbHi ↦
  g2EqTab z [one] (a.take 3) >>= fun taLo ↦ g2EqTab z [one] (a.drop 3) >>= fun taHi ↦
  mapB (lowG z taLo tbLo 0) (List.range 8) >>= fun L0 ↦ mapB (lowG z taLo tbLo 1) (List.range 8) >>= fun L1 ↦
  mapB (highG z taHi tbHi) (List.range 8) >>= fun H ↦
  mapB (shiftG z L0 L1 H) (List.range 64) >>= fun sh ↦
  mapB (laneFormG z B fun s ↦ sh.getD (s % 64) z) (List.range 25)

/-- Lane `L`'s weight from the slot coefficients `A`, `Bc` (15 each), `λ` and `W'` (`hLaneW`'s body). -/
def laneHG (z lam : C2) (A Bc W : List C2) (L : ℕ) : BM C2 :=
  let r := L / 5
  let x := L % 5
  let w (i : ℕ) : C2 := W.getD (5 * r + i % 5) z
  let a (h : ℕ) : C2 := A.getD (5 * h + r) z
  let b (h : ℕ) : C2 := Bc.getD (5 * h + r) z
  g2Add (w x) (w (x + 3)) >>= fun s ↦
  (if x = 0 then g2Mul (b 2) (w 3) (a 0)
    else if x = 1 then g2Mul (b 0) (w 4) z >>= fun t ↦ g2Mul (b 1) (w 0) t
    else if x = 2 then pure (a 1)
    else if x = 3 then g2Mul (b 1) (w 1) z >>= fun t ↦ g2Mul (b 2) (w 2) t
    else pure (a 2)) >>= fun rest ↦
  g2Mul lam s rest

/-- **The next lane weights `Y'`** (`hLaneW W eL m₀ m₁ β κ`) as 25 cells: `λ = m₁ · eL[7] · κ`, the slot
coefficients `A_S = (β or β²) · eL[S mod 8]`, `B_S = (m₀ or m₁) · eL[S mod 8]` (`S < 15`), then each lane. -/
def hLaneWG (z : C2) (eL : List C2) (m0 m1 β kap : C2) (W : List C2) : BM (List C2) :=
  g2Mul m1 (eL.getD 7 z) z >>= fun t ↦ g2Mul t kap z >>= fun lam ↦
  g2Mul β β z >>= fun β2 ↦
  mapB (fun S ↦ g2Mul (if S < 8 then β else β2) (eL.getD (S % 8) z) z) (List.range 15) >>= fun A ↦
  mapB (fun S ↦ g2Mul (if S < 8 then m0 else m1) (eL.getD (S % 8) z) z) (List.range 15) >>= fun Bc ↦
  mapB (laneHG z lam A Bc W) (List.range 25)

/-- **The next value** `v_L + β(m₀ + β(m₁ + e₇))` (`nextValueH`, Horner form). -/
def nextValueG (vL m0 m1 β e7 : C2) : BM C2 :=
  g2Add m1 e7 >>= fun t1 ↦ g2Mul β t1 m0 >>= fun t2 ↦ g2Mul β t2 vL

/-! ## The layer -/

/-- **The H(0) layer on a claim** whose iota weights are `fs` (`K.layer6ShH` item for item). -/
def layBodyH (κ step q : ℕ) (claim : ClaimCH) (gate : Cell) (z one : C2) (fs : List C2) : BM ClaimCH :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let m0 := ld2 (lMH κ q)
  let m1 := ld2 (lMH κ q + 2)
  let β := ld2 (lEH κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 6 (lC κ q) vp.1 >>= fun zv ↦
  sc2 3 (lDH κ q) zv.2 >>= fun lv ↦
  g2EqTab z [one] lv.1 >>= fun eL ↦
  lfG z one claim.Y claim.pHi zv.1 >>= fun W ↦
  hLaneWG z eL m0 m1 β kap W >>= fun Y ↦
  nextValueG lv.2 m0 m1 β (eL.getD 7 z) >>= fun v' ↦
  pure ⟨v', mu', vp.2, zv.1, Y⟩

/-- **The H(0) layer gadget**: `z`, `1`, `A = eq(pHi)`, the iota weights on `Y`, then `layBodyH`. -/
def layer6GH (κ step q : ℕ) (claim : ClaimCH) (gate : Cell) : BM ClaimCH :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] claim.pHi >>= fun A ↦ ltIotaG z claim.Y A >>= fun fs ↦
  layBodyH κ step q claim gate z one fs

/-- The H(0) layers `steps`, each `layEnd (P17H.layerTapeH κ)` lanes after the last. -/
def laysGH (κ : ℕ) : List ℕ → ℕ → ClaimCH → Cell → BM ClaimCH
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6GH κ step q claim gate >>= fun o ↦ laysGH κ steps (layEnd (P17H.layerTapeH κ) q) o gate

/-- **The H(0) tree's 24 layers**, lanes from `q`: the leader's layer 0 (`layer6G κ 0`, on the `first` claim), the
converter `ltToLy`, then the H(0) layers at steps `1 … 23` from `layEnd (P17H.layerTape κ) q`. -/
def layers6GH (κ q : ℕ) (claim0 : ClaimC) (gate : Cell) : BM ClaimCH :=
  layer6G κ 0 q claim0 gate >>= fun c1 ↦
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦
  ltToLy z one c1 gate >>= fun h1 ↦
  laysGH κ (List.range' 1 23) (layEnd (P17H.layerTape κ) q) h1 gate

end Lvm6.QK
