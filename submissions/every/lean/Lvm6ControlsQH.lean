-- New for every H(0) (Δ5 C2): controls of the circuit's H(0) tree layer, tree end and tree batch gadgets.
import Lvm6QKTreeH
import Lvm6ControlsHeadH
import Lvm6QKLaneG

/-!
# Controls of the H(0) tree gadgets (Δ5 C2)

* lanes `lDH lMH lEH`, `lay_layerH`: positive `lDH_eq` (`lC + 6 · 16`), `lMH_eq` (`+ 3 · 14`), `lEH_eq` (`+ 4`), and
  `layerTapeH_end` (the items end 10 lanes after `β`'s group); negative `lDH_ne` (the leader's `t₀` lane `lD` is 5
  rounds, 80 lanes, later).
* `treeEndCoreW`: positive `En.treeEndCore_eq_W` (in `Lvm6QKTreeH`: the leader's end is exactly `wDataG` then
  `treeEndCoreW`). `treeEndGH` is `treeEndCoreW` on `eq(pHi)` and `Y`; its semantic control is S3 (Δ6).
* `treeG6H`: positive `treeItemsH_split` (the H(0) tree items are the head, layer 0, 23 H(0) layers and the end,
  the lanes `treeG6H` places them at); negative `treeG6H_q2_ne` (the end's lane is 920 lanes before the leader's).
* `laysGH`, `layers6GH`: positive `laysGH_nil`, `laysGH_cons`; negative `layers_count` (`range' 1 23` has 23
  steps, not 24).
-/

set_option autoImplicit false

namespace Lvm6.QK

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-- **Positive** (`lDH`): the slot rounds start six count-4 rounds (16 lanes each) after `lC`. -/
theorem lDH_eq (κ q : ℕ) : lDH κ q = lC κ q + 96 := by
  simp only [lDH, rep, rnd, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append,
    List.nil_append, layEnd]

/-- **Positive** (`lMH`): `m₀` is three count-3 rounds (14 lanes each) after `lDH`. -/
theorem lMH_eq (κ q : ℕ) : lMH κ q = lDH κ q + 42 := by
  simp only [lMH, rep, rnd, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append,
    List.nil_append, layEnd]

/-- **Positive** (`lEH`): `β`'s group is after `m₀ m₁` (2 values, 4 lanes). -/
theorem lEH_eq (κ q : ℕ) : lEH κ q = lMH κ q + 4 := by
  simp only [lEH, layEnd]

/-- **Positive** (`lay_layerH`): the H(0) layer's items end where the lanes do (`β`'s group 10 lanes on). -/
theorem layerTapeH_end (κ q : ℕ) : layEnd (P17H.layerTapeH κ) q = lEH κ q + 10 := by
  rw [lay_layerH]
  simp only [lEH, lMH, lDH, lC, lB, lA, layEnd_append]
  rfl

/-- **Negative** (`lDH`): the leader's `t₀` lane `lD` is eleven count-4 rounds after `lC`, five more than `lDH`. -/
theorem lDH_ne (κ q : ℕ) : lD κ q = lDH κ q + 80 := by
  simp only [lD, lDH, rep, rnd, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append,
    List.nil_append, layEnd]

/-- `layEnd` adds the items' lane length. -/
theorem layEnd_add : ∀ (l : List Item) (a b : ℕ), layEnd l (a + b) = a + layEnd l b
  | [], _, _ => rfl
  | it :: its, a, b => by
    cases it <;> simp only [layEnd, Nat.add_assoc] <;> exact layEnd_add its _ _

theorem layEnd_shift (l : List Item) (a : ℕ) : layEnd l a = a + layEnd l 0 := by
  simpa using layEnd_add l a 0

theorem layEnd_repN (l : List Item) : ∀ (n a : ℕ), layEnd (rep n l) a = a + n * layEnd l 0
  | 0, a => by simp [rep, layEnd]
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repN l n, layEnd_shift l a, Nat.succ_mul]
    omega

/-- The H(0) layer at `κ = 18` spans 452 lanes. -/
theorem layEnd_layerTapeH_18 : layEnd (P17H.layerTapeH 18) 0 = 452 := by
  rw [lay_layerH]
  simp only [layEnd_append, layEnd_repN, rnd, layEnd]

/-- The leader's layer at `κ = 18` spans 492 lanes. -/
theorem layEnd_layerTape_18 : layEnd (P18.layerTape 18) 0 = 492 := by
  rw [lay_layer]
  simp only [layEnd_append, layEnd_repN, rnd, layEnd]

/-- **Negative** (`treeG6H`): at `κ = 18` the H(0) end's lane is not the leader's (`rep 24 layerTape`): 23 layers
of 40 lanes fewer (452 lanes for 492). -/
theorem treeG6H_q2_ne (q : ℕ) :
    layEnd (P17H.layerTape 18 ++ rep 23 (P17H.layerTapeH 18)) q + 920 = layEnd (rep 24 (P18.layerTape 18)) q := by
  have e1 := layEnd_layerTapeH_18
  have e2 := layEnd_layerTape_18
  rw [layerTape_P17H, layEnd_append, layEnd_repN, layEnd_repN, layEnd_shift _ q]
  omega

/-- **Positive** (`laysGH`): no steps hand the claim on. -/
theorem laysGH_nil (κ q : ℕ) (claim : ClaimCH) (gate : Cell) : laysGH κ [] q claim gate = pure claim := rfl

/-- **Positive** (`laysGH`): a step is one H(0) layer, then the rest one layer's lanes on. -/
theorem laysGH_cons (κ step q : ℕ) (steps : List ℕ) (claim : ClaimCH) (gate : Cell) :
    laysGH κ (step :: steps) q claim gate =
      (layer6GH κ step q claim gate >>= fun o ↦ laysGH κ steps (layEnd (P17H.layerTapeH κ) q) o gate) := rfl

/-- **Negative** (`layers6GH`): the H(0) layers are 23 (after layer 0), not 24. -/
theorem layers_count : (List.range' 1 23).length = 23 ∧ (List.range' 1 23).length ≠ 24 := by decide

/-! ## The next value and the lane weights, evaluated

The positives `hs_nextValueG`, `hs_hLaneWG`, `hs_lfG` moved unchanged to `Lvm6QKLaneG` (Δ6: the H(0) layer's
proofs use them); the negative stays here. -/

section Sem

open LeanVM.Parameters (E2)
open Lvm.Q2 Lvm.Har Lvm6.H

variable {c : Ctx} {M : Mem}

/-- **Negative** (`nextValueG`): with `m₀`, `m₁` swapped the cell is not `nextValueH v_L m₀ m₁ β eL`
(`m₀ ≠ m₁`, `β ∉ {0, 1}`). -/
theorem hs_nextValueG_swap (vL m0 m1 β e7 : C2) (eL : Array E2) (he7 : ev2 M e7 = eL.getD 7 0)
    (hm : ev2 M m0 ≠ ev2 M m1) (hb0 : ev2 M β ≠ 0) (hb1 : ev2 M β ≠ 1) :
    Hs c M (nextValueG vL m1 m0 β e7)
      (fun r ↦ ev2 M r ≠ nextValueH (ev2 M vL) (ev2 M m0) (ev2 M m1) (ev2 M β) eL) :=
  hs_mono (hs_nextValueG vL m1 m0 β e7 eL he7) fun r hr ↦ by
    rw [hr]
    exact fun h ↦ Lvm6.ControlsH.nextValueH_m0m1 _ _ _ _ eL hm hb0 hb1 h.symm

end Sem

end Lvm6.QK
