-- New for every H(0) (Δ6 cone): the circuit-level lemmas the H(0) layer's proofs use, moved unchanged out of the
-- controls modules: `hs_nextValueG`, `hs_hLaneWG`, `hs_lfG`, `treeItemsH_split`, `layerTape_P17H` (from
-- `Lvm6ControlsQH`) and S2's proof `ltToLy_har`
-- (from `Lvm6ControlsHeadH`). The controls modules import this one; their docstrings still call these positives.
import Lvm6QKTreeH
import Lvm6StmtQH
import Lvm6VTwLH

/-!
# The H(0) layer's circuit lemmas (Δ6 cone)

* **`hs_nextValueG`**, **`hs_hLaneWG`**, **`hs_lfG`**: the next value, the lane weights and the per-lane forms,
  evaluated (the positives of `nextValueG`, `hLaneWG`, `lfG`).
* **`ltToLy_har`**: S2 `LtToLyStmt` holds.
* `treeItemsH_split`, `layerTape_P17H` (from `Lvm6ControlsQH`): the H(0) tree items' split and layer 0.
-/

set_option autoImplicit false

namespace Lvm6.QK

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-! ## The H(0) tree items (moved from `Lvm6ControlsQH`) -/

/-- **Positive** (`treeG6H`): the H(0) tree items are the head, layer 0, 23 H(0) layers and the end. -/
theorem treeItemsH_split (κ : ℕ) :
    treeItemsH κ = headItems κ ++ ((P17H.layerNoRmfe κ ++ rep 23 (P17H.layerNoRmfeH κ)) ++ treeEndItems) := by
  simp only [treeItemsH, Lvm6.Shape.treePartH, ↓reduceIte, Lvm6.Shape.keccakCoreNoRmfeH, headItems,
    treeEndItems, List.cons_append, List.nil_append, List.append_assoc,
    show κ - 1 - 1 = κ - 2 by omega]
  rfl

/-- `P17H`'s layer 0 is the leader's unpacked layer. -/
theorem layerNoRmfe_P17H (κ : ℕ) : P17H.layerNoRmfe κ = P18.layerNoRmfe κ := by
  simp only [Lvm6.Shape.layerNoRmfe]
  rfl

section Sem

open LeanVM.Parameters (E2)
open Lvm.Q2 Lvm.Har Lvm6.H

variable {c : Ctx} {M : Mem}

/-- **Positive** (`nextValueG`): its cell holds `nextValueH v_L m₀ m₁ β eL` when `e₇` holds `eL[7]`. -/
theorem hs_nextValueG (vL m0 m1 β e7 : C2) (eL : Array E2) (he7 : ev2 M e7 = eL.getD 7 0) :
    Hs c M (nextValueG vL m0 m1 β e7)
      (fun r ↦ ev2 M r = nextValueH (ev2 M vL) (ev2 M m0) (ev2 M m1) (ev2 M β) eL) :=
  hs_bind (hs2_add m1 e7) fun t1 h1 ↦ hs_bind (hs2_mul β t1 m0) fun t2 h2 ↦
    hs_mono (hs2_mul β t2 vL) fun r hr ↦ by
      rw [hr, h2, h1, he7, nextValueH]
      ring

/-- **Positive** (`hLaneWG`): its 25 cells hold `hLaneW W' eL m₀ m₁ β κ` when `W`, `eL` hold `W'`, `eL`. -/
theorem hs_hLaneWG {z : C2} (hz : ev2 M z = 0) (eL : List C2) (eLa : Array E2)
    (heL : ∀ i, ev2 M (eL.getD i z) = eLa.getD i 0) (m0 m1 β kap : C2) (W : List C2) (Wa : Array E2)
    (hW : ∀ i, ev2 M (W.getD i z) = Wa.getD i 0) :
    Hs c M (hLaneWG z eL m0 m1 β kap W) (fun rs ↦ rs.map (ev2 M) =
      (List.range 25).map fun L ↦ (hLaneW Wa eLa (ev2 M m0) (ev2 M m1) (ev2 M β) (ev2 M kap)).getD L 0) := by
  unfold hLaneWG
  refine hs_bind (hs2_mul _ _ _) fun t ht ↦ hs_bind (hs2_mul _ _ _) fun lam hlam ↦
    hs_bind (hs2_mul _ _ _) fun β2 hβ2 ↦ ?_
  refine hs_bind (hs2_mapB _ (fun S ↦ slotA eLa (ev2 M β) S) _ fun S _ ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
    fun A hA ↦ ?_
  · rw [hr, hz, add_zero, heL, slotA]
    split_ifs
    · rfl
    · rw [hβ2, hz, add_zero]
  refine hs_bind (hs2_mapB _ (fun S ↦ slotB eLa (ev2 M m0) (ev2 M m1) S) _ fun S _ ↦
    hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_) fun Bc hB ↦ ?_
  · rw [hr, hz, add_zero, heL, slotB]
    split_ifs <;> rfl
  have hAv : ∀ k < 15, ev2 M (A.getD k z) = slotA eLa (ev2 M β) k := fun k hk ↦ by
    rw [ev2_getDz hA hz, getD_map_range _ hk]
  have hBv : ∀ k < 15, ev2 M (Bc.getD k z) = slotB eLa (ev2 M m0) (ev2 M m1) k := fun k hk ↦ by
    rw [ev2_getDz hB hz, getD_map_range _ hk]
  have hl : ev2 M lam = ev2 M m1 * eLa.getD 7 0 * ev2 M kap := by rw [hlam, ht, heL, hz, add_zero, add_zero]
  refine hs2_mapB _ _ _ fun L hL ↦ ?_
  have hL' : L < 25 := List.mem_range.mp hL
  simp only [hLaneW]
  rw [Lvm6.V.getD_map_range _ hL']
  unfold laneHG
  refine hs_bind (hs2_add _ _) fun sv hsv ↦ ?_
  have hr5 : L / 5 < 5 := by omega
  have hA0 := hAv (L / 5) (by omega)
  have hA1 := hAv (5 + L / 5) (by omega)
  have hA2 := hAv (10 + L / 5) (by omega)
  have hB0 := hBv (L / 5) (by omega)
  have hB1 := hBv (5 + L / 5) (by omega)
  have hB2 := hBv (10 + L / 5) (by omega)
  rcases (by omega : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4) with hx | hx | hx | hx | hx <;>
    simp only [hx, ↓reduceIte, Nat.reduceEqDiff] at hsv ⊢
  · exact hs_bind (hs2_mul _ _ _) fun rest hr ↦ hs_mono (hs2_mul _ _ _) fun r hr' ↦ by
      rw [hr', hr, hsv, hl]
      simp only [hW, hA0, hA1, hA2, hB0, hB1, hB2, Nat.zero_mod, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
      ring
  · exact hs_bind (hs_bind (hs2_mul _ _ _) fun t1 h1 ↦ hs_mono (hs2_mul _ _ _) fun t2 h2 ↦ h2.trans (by
        rw [h1, hz, add_zero])) fun rest hr ↦ hs_mono (hs2_mul _ _ _) fun r hr' ↦ by
      rw [hr', hr, hsv, hl]
      simp only [hW, hA0, hA1, hA2, hB0, hB1, hB2, Nat.zero_mod, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
      ring
  · exact hs_bind (hs_pure (P := fun r ↦ r = _) rfl) fun rest hr ↦ hs_mono (hs2_mul _ _ _) fun r hr' ↦ by
      rw [hr', hr, hsv, hl]
      simp only [hW, hA0, hA1, hA2, hB0, hB1, hB2, Nat.zero_mod, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
  · exact hs_bind (hs_bind (hs2_mul _ _ _) fun t1 h1 ↦ hs_mono (hs2_mul _ _ _) fun t2 h2 ↦ h2.trans (by
        rw [h1, hz, add_zero])) fun rest hr ↦ hs_mono (hs2_mul _ _ _) fun r hr' ↦ by
      rw [hr', hr, hsv, hl]
      simp only [hW, hA0, hA1, hA2, hB0, hB1, hB2, Nat.zero_mod, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
      ring
  · exact hs_bind (hs_pure (P := fun r ↦ r = _) rfl) fun rest hr ↦ hs_mono (hs2_mul _ _ _) fun r hr' ↦ by
      rw [hr', hr, hsv, hl]
      simp only [hW, hA0, hA1, hA2, hB0, hB1, hB2, Nat.zero_mod, Nat.zero_add, Nat.mul_zero, Nat.mul_one]

open Lvm.Q1 (eqAtG rotSumG laneFormF lowTabG highTabG shiftLHG shift_LHG) in
/-- **Positive** (`lfG`): its 25 cells hold the per-lane forms `laneForm(B, rotSum(eq(pz), eq(a)))`, the readout of
a claim on `Lᵀ(eq(a) ⊗ B)` at `pz` (`ltDotG`'s stage before its final dot). -/
theorem hs_lfG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (B : List C2) (Bv : List E2)
    (hB : B.map (ev2 M) = Bv) (a : List C2) (ha : a.length = 6) (pz : List C2) (hpz : pz.length = 6) :
    Hs c M (lfG z one B a pz) (fun lf ↦ lf.map (ev2 M) = (List.range 25).map fun l ↦
      laneFormF Bv (rotSumG (eqAtG (pz.map (ev2 M))) (eqAtG (a.map (ev2 M)))) l) := by
  have hz' := ev2_zero hz
  have hav : (a.map (ev2 M)).length = 6 := by simp [ha]
  have hbv : (pz.map (ev2 M)).length = 6 := by simp [hpz]
  refine hs_bind (hs_tab hz hone _) fun tbLo htbLo ↦ hs_bind (hs_tab hz hone _) fun tbHi htbHi ↦
    hs_bind (hs_tab hz hone _) fun taLo htaLo ↦ hs_bind (hs_tab hz hone _) fun taHi htaHi ↦ ?_
  rw [List.map_take] at htbLo
  rw [List.map_drop] at htbHi
  rw [List.map_take] at htaLo
  rw [List.map_drop] at htaHi
  have hlow : ∀ cc, ∀ rl ∈ List.range 8, Hs c M (lowG z taLo tbLo cc rl)
      (fun r ↦ ev2 M r = lowTabG (a.map (ev2 M)) (pz.map (ev2 M)) cc rl) := fun cc rl _ ↦
    hs_mono (hs2_dot z _) fun r hr ↦ by
      rw [hr, hz', zero_add, lowTabG, sumF_eq_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
      simp only [Function.comp_apply, apply_ite (ev2 M), ev2_getDz htbLo hz', ev2_getDz htaLo hz', hz',
        mul_ite, mul_zero, eqAtG]
  refine hs_bind (hs2_mapB _ _ _ (hlow 0)) fun L0 hL0 ↦ hs_bind (hs2_mapB _ _ _ (hlow 1)) fun L1 hL1 ↦
    hs_bind (hs2_mapB _ (fun k ↦ highTabG (a.map (ev2 M)) (pz.map (ev2 M)) k) _ fun k _ ↦
      hs_mono (hs2_dot z _) fun r hr ↦ by
        rw [hr, hz', zero_add, highTabG, sumF_eq_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
        simp only [Function.comp_apply, ev2_getDz htbHi hz', ev2_getDz htaHi hz', eqAtG]) fun H hH ↦ ?_
  have hL0' : ∀ rl < 8, ev2 M (L0.getD rl z) = lowTabG (a.map (ev2 M)) (pz.map (ev2 M)) 0 rl :=
    fun rl h ↦ by rw [ev2_getDz hL0 hz', getD_map_range _ h]
  have hL1' : ∀ rl < 8, ev2 M (L1.getD rl z) = lowTabG (a.map (ev2 M)) (pz.map (ev2 M)) 1 rl :=
    fun rl h ↦ by rw [ev2_getDz hL1 hz', getD_map_range _ h]
  have hH' : ∀ k < 8, ev2 M (H.getD k z) = highTabG (a.map (ev2 M)) (pz.map (ev2 M)) k :=
    fun k h ↦ by rw [ev2_getDz hH hz', getD_map_range _ h]
  refine hs_bind (hs2_mapB _ (fun r ↦ shiftLHG (a.map (ev2 M)) (pz.map (ev2 M)) r) _
    fun r hr ↦ hs_bind (hs2_mul _ _ _) fun t ht ↦ hs_mono (hs2_mul _ _ _) fun u hu ↦ by
      have hr64 : r < 64 := List.mem_range.mp hr
      rw [hu, ht, hz', add_zero, hL0' _ (Nat.mod_lt _ (by norm_num)), hL1' _ (Nat.mod_lt _ (by norm_num)),
        hH' (r / 8) (by omega), hH' _ (Nat.mod_lt _ (by norm_num)), shiftLHG]) fun sh hsh ↦ ?_
  have hsh' : ∀ s, ev2 M (sh.getD (s % 64) z) =
      rotSumG (eqAtG (pz.map (ev2 M))) (eqAtG (a.map (ev2 M))) s := fun s ↦ by
    rw [ev2_getDz hsh hz', getD_map_range _ (Nat.mod_lt s (by norm_num : (64 : ℕ) > 0)),
      ← shift_LHG hav hbv (Nat.mod_lt _ (by norm_num)), rotSum_mod]
  exact hs2_mapB _ _ _ fun l _ ↦ hs_mono (hs_laneFormG hz B Bv hB _ l) fun r hr ↦ by
    rw [hr]
    exact congrArg (fun R ↦ laneFormF Bv R l) (funext hsh')

end Sem

section Conv

open LeanVM.Parameters (E2)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V

variable {c : Ctx} {M : Mem}

/-- **Positive** (`ltToLy`, S2): `LtToLyStmt` holds. -/
theorem ltToLy_har : LtToLyStmt := by
  intro z one claim gate c M hz hone _ hlt cl hrep
  obtain ⟨pos, β, hw, hl⟩ := hlt
  have hW := hrep.2.2.2
  simp only [hw, wOf] at hW
  unfold ltToLy
  rw [hw]
  simp only [hl, ↓reduceIte]
  refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
    hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun Y hY ↦
      hsA_pure ⟨⟨hrep.1, hrep.2.1, hrep.2.2.1, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hW, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
    simp only [wOfH, hY, List.map_take]
  · simp [hl]
  · rw [← List.length_map (f := ev2 M), hY]
    simp [laneWB]

end Conv

end Lvm6.QK
