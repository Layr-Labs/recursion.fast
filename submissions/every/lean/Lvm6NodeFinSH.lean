-- Wave 1A (RideH1 + FROB6 + P17 WHIR): output cell lengths `OutShapeH` of `node6EH`.
import Lvm6NodeFinS
import Lvm6NodeQHarH

set_option autoImplicit false

namespace Lvm6.Node.Fin

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep
open Lvm6.RideH1 (Rider1 l0Plan zPlan sPlan)
open Lvm6.RideH1.Q (QProg RSt1C RidePreOutC preRidersG preRidersG_runs endProg1G runSegsG layer0RGH1 layerHRGH1 layersHRGH1 ridePrefixGH1 startPtC)

variable {c : Ctx} {M : Mem}

/-- **Output cell lengths of `node6EH` (`RidePreOutC`)** needed by `claimsAt_realH` and `vals_realH`. -/
structure OutShapeH (o : RidePreOutC) : Prop where
  spV : o.st.spV.length = 25
  lkVals : o.st.lkVals.length = 4
  ry : o.st.ry.length = Lvm.Typed.yVars

/-- Static tracker for `OutShapeH` along the Wave 1A rider schedule. -/
private structure QShape (p : QProg × Bool × Bool) (st : RSt1C) : Prop where
  hspV : st.spV.length = 25
  hHeld : ∀ r, (st.heldPt r).length = p.1.get r
  hLk : p.2.1 = true → st.lkVals.length = 4
  hWire : p.2.2 = true → st.ry.length = Lvm.Typed.yVars

private def qAfterEnd2 (p : QProg × Bool × Bool) (r : Rider1) : Option (QProg × Bool × Bool) :=
  (p.1.afterEnd r).map fun p1 ↦
    match r with
    | .link => (p1, true, p.2.2)
    | .wire => (p1, p.2.1, true)
    | _ => (p1, p.2.1, p.2.2)

private def qSteps2 (p : QProg × Bool × Bool) : List Lvm6.RideH1.Seg → Option (QProg × Bool × Bool)
  | [] => some p
  | .plain _ :: rest => qSteps2 p rest
  | .ride r k₀ m false :: rest =>
    if k₀ = 0 ∨ p.1.get r = k₀ then qSteps2 (p.1.set r (k₀ + m), p.2) rest else none
  | .ride r k₀ m true :: rest =>
    if (k₀ = 0 ∨ p.1.get r = k₀) ∧ k₀ + m = r.len then
      (qAfterEnd2 p r).bind fun p' ↦ qSteps2 p' rest
    else none

private def qLayers2 (p : QProg × Bool × Bool) : List ℕ → Option (QProg × Bool × Bool)
  | [] => some p
  | L :: Ls =>
    (qSteps2 p (zPlan L)).bind fun p1 ↦
    (qSteps2 p1 (sPlan L)).bind fun p2 ↦
    qLayers2 p2 Ls

private theorem w1a_qLayers2_done :
    ((qSteps2 ({}, false, false) l0Plan).bind fun p0 ↦
      (qLayers2 p0 (List.range' 1 23)).map fun pf ↦ pf.2.1 && pf.2.2) = some true := by
  decide

private theorem hs_sc2_len' (R q : ℕ) (claim : C2) : Hs c M (sc2 R q claim) fun o ↦ o.1.length = R :=
  hs_mono (hs_sc2 R q claim) fun _ h ↦ sc2_len h

private theorem hs_preRidersG_qshape (a : ℕ) :
    Hs c M (preRidersG a) (QShape ({}, false, false)) :=
  hs_mono (preRidersG_runs a) fun _ h ↦ ⟨h.1.hspV, h.1.hHeld, (fun hc ↦ by cases hc), (fun hc ↦ by cases hc)⟩

private theorem hs_endProg1G_qshape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) (z one : C2) (r : Rider1) (q : ℕ)
    (pt : List C2) (st : RSt1C) (gate : Cell)
    {p p' : QProg × Bool × Bool} (hs : QShape p st) (hpt : pt.length = r.len)
    (hEnd : qAfterEnd2 p r = some p') :
    Hs c M (endProg1G Ti pubC ain yIn own ownY B K₁ K₂ z one r q pt st gate) fun o ↦ QShape p' o.2 := by
  unfold qAfterEnd2 at hEnd
  cases r with
  | spOut =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, hs.hHeld, hs.hLk, hs.hWire⟩
  | spL0 =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, fun r ↦ by simpa [QProg.get] using hs.hHeld r, hs.hLk, hs.hWire⟩
  | spL1 =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, fun r ↦ by simpa [QProg.get] using hs.hHeld r, hs.hLk, hs.hWire⟩
  | spL2 =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, fun r ↦ by simpa [QProg.get] using hs.hHeld r, hs.hLk, hs.hWire⟩
  | spEnd =>
    simp only [QProg.afterEnd] at hEnd
    split at hEnd
    · simp only [Option.map_some, Option.some.injEq] at hEnd; subst hEnd
      dsimp only [endProg1G]
      cases st.spCl.w <;> (repeat refine hs_bind_n fun _ ↦ ?_) <;>
        exact hs_pure ⟨hs.hspV, hs.hHeld, hs.hLk, hs.hWire⟩
    · simp at hEnd
  | link =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, hs.hHeld, fun _ ↦ by simp, hs.hWire⟩
  | zc =>
    simp only [QProg.afterEnd, Option.map_some, Option.some.injEq] at hEnd; subst hEnd
    dsimp only [endProg1G]
    repeat refine hs_bind_n fun _ ↦ ?_
    exact hs_pure ⟨hs.hspV, fun r ↦ by simpa [QProg.get] using hs.hHeld r, hs.hLk, hs.hWire⟩
  | wire =>
    simp only [QProg.afterEnd] at hEnd
    split at hEnd
    · simp only [Option.map_some, Option.some.injEq] at hEnd; subst hEnd
      dsimp only [endProg1G]
      repeat refine hs_bind_n fun _ ↦ ?_
      exact hs_pure ⟨hs.hspV, hs.hHeld, hs.hLk, fun _ ↦ hpt⟩
    · simp at hEnd

private theorem hs_runSegsG_qshape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) (z one : C2) (d : ℕ) :
    ∀ (ss : List Lvm6.RideH1.Seg) (q : ℕ) (cv : C2) (st : RSt1C) (gate : Cell)
      {p p' : QProg × Bool × Bool}, QShape p st → qSteps2 p ss = some p' →
      Hs c M (runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d ss q cv st gate) fun o ↦ QShape p' o.2.2
  | [], _, _, _, _, _, _, hs, hEq => by
    simp only [qSteps2, Option.some.injEq] at hEq; subst hEq
    exact hs_pure hs
  | .plain m :: rest, q, cv, st, gate, p, p', hs, hEq => by
    simp only [qSteps2] at hEq
    dsimp only [runSegsG]
    refine hs_bind_n fun lv ↦ ?_
    exact hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ z one d rest _ lv.2 st gate hs hEq)
      fun _ hr ↦ hs_pure hr
  | .ride r k₀ m false :: rest, q, cv, st, gate, p, p', hs, hEq => by
    simp only [qSteps2] at hEq
    split at hEq
    · rename_i hk
      dsimp only [runSegsG]
      refine hs_bind_n fun _ ↦ hs_bind_n fun v0 ↦ ?_
      have hsc : Hs c M (if d = 3 then sc4 m (q + 10) v0 else sc2 m (q + 10) v0) fun lv ↦ lv.1.length = m := by
        split_ifs
        · exact Lvm6.QK.hs_sc4_len m _ _
        · exact hs_sc2_len' m _ _
      refine hs_bind hsc fun lv hlv ↦ hs_bind_n fun _ ↦ ?_
      have hst' : QShape (p.1.set r (k₀ + m), p.2) (st.setHeld r (ld2 (layEnd (rep m (rnd d 2)) (q + 10))) (startPtC st r k₀ ++ lv.1)) := by
        refine ⟨hs.hspV, fun r' ↦ ?_, hs.hLk, hs.hWire⟩
        rw [QProg.get_set]
        dsimp only [RSt1C.setHeld]
        split_ifs with hr'
        · subst hr'
          rw [List.length_append, hlv]
          unfold startPtC
          split_ifs with hpos
          · rw [hs.hHeld r']
            rcases hk with hk0 | hkEq
            · omega
            · rw [hkEq]
          · have hk0 : k₀ = 0 := by omega
            simp [hk0]
        · exact hs.hHeld r'
      exact hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ z one d rest _ _ _ gate hst' hEq)
        fun _ hr ↦ hs_pure hr
    · simp at hEq
  | .ride r k₀ m true :: rest, q, cv, st, gate, p, p', hs, hEq => by
    simp only [qSteps2] at hEq
    split at hEq
    · rename_i hcond
      obtain ⟨hk, hlen⟩ := hcond
      cases hAe : qAfterEnd2 p r with
      | none => rw [hAe] at hEq; simp at hEq
      | some pMid =>
        rw [hAe, Option.bind_some] at hEq
        dsimp only [runSegsG]
        refine hs_bind_n fun _ ↦ hs_bind_n fun v0 ↦ ?_
        have hsc : Hs c M (if d = 3 then sc4 m (q + 10) v0 else sc2 m (q + 10) v0) fun lv ↦ lv.1.length = m := by
          split_ifs
          · exact Lvm6.QK.hs_sc4_len m _ _
          · exact hs_sc2_len' m _ _
        refine hs_bind hsc fun lv hlv ↦ ?_
        have hpt : (startPtC st r k₀ ++ lv.1).length = r.len := by
          rw [List.length_append, hlv]
          unfold startPtC
          split_ifs with hpos
          · rw [hs.hHeld r]
            rcases hk with hk0 | hkEq
            · omega
            · rw [hkEq, hlen]
          · have hk0 : k₀ = 0 := by omega
            simp [hk0] at hlen ⊢
            exact hlen
        refine hs_bind (hs_endProg1G_qshape Ti pubC ain yIn own ownY B K₁ K₂ z one r _ _ st gate hs hpt hAe)
          fun er her ↦ hs_bind_n fun _ ↦ ?_
        exact hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ z one d rest _ _ er.2 gate her hEq)
          fun _ hr ↦ hs_pure hr
    · simp at hEq

private theorem hs_layer0RGH1_qshape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ q : ℕ) (claim : ClaimC) (rlane : List C2)
    (st : RSt1C) (gate : Cell) {p p' : QProg × Bool × Bool} (hs : QShape p st) (hEq : qSteps2 p l0Plan = some p') :
    Hs c M (layer0RGH1 Ti pubC ain yIn own ownY B K₁ K₂ q claim rlane st gate) fun o ↦ QShape p' o.2 := by
  dsimp only [layer0RGH1]
  iterate 7 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ _ _ 3 l0Plan _ _ st gate hs hEq) fun r1 hr1 ↦ ?_
  repeat refine hs_bind_n fun _ ↦ ?_
  exact hs_pure hr1

private theorem hs_layerHRGH1_qshape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ L q : ℕ) (claim : ClaimCH) (st : RSt1C) (gate : Cell)
    {p p1 p2 : QProg × Bool × Bool} (hs : QShape p st) (hZ : qSteps2 p (zPlan L) = some p1)
    (hS : qSteps2 p1 (sPlan L) = some p2) :
    Hs c M (layerHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ L q claim st gate) fun o ↦ QShape p2 o.2 := by
  dsimp only [layerHRGH1]
  iterate 7 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ _ _ 3 (zPlan L) _ _ st gate hs hZ)
    fun rz hrz ↦ ?_
  refine hs_bind (hs_runSegsG_qshape Ti pubC ain yIn own ownY B K₁ K₂ _ _ 2 (sPlan L) _ _ rz.2.2 gate hrz hS)
    fun rs hrs ↦ ?_
  repeat refine hs_bind_n fun _ ↦ ?_
  exact hs_pure hrs

private theorem hs_layersHRGH1_qshape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimCH) (st : RSt1C) (gate : Cell)
      {p pf : QProg × Bool × Bool}, QShape p st → qLayers2 p Ls = some pf →
      Hs c M (layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ Ls q claim st gate) fun o ↦ QShape pf o.2
  | [], _, _, _, _, _, _, hs, hEq => by
    simp only [qLayers2, Option.some.injEq] at hEq; subst hEq
    exact hs_pure hs
  | L :: Ls, q, claim, st, gate, p, pf, hs, hEq => by
    simp only [qLayers2] at hEq
    cases hZ : qSteps2 p (zPlan L) with
    | none => rw [hZ] at hEq; simp at hEq
    | some p1 =>
      rw [hZ, Option.bind_some] at hEq
      cases hS : qSteps2 p1 (sPlan L) with
      | none => rw [hS] at hEq; simp at hEq
      | some p2 =>
        rw [hS, Option.bind_some] at hEq
        dsimp only [layersHRGH1]
        refine hs_bind (hs_layerHRGH1_qshape Ti pubC ain yIn own ownY B K₁ K₂ L q claim st gate hs hZ hS)
          fun r hr ↦ hs_layersHRGH1_qshape Ti pubC ain yIn own ownY B K₁ K₂ Ls _ r.1 r.2 gate hr hEq

/-- **`node6EH`'s output cells have `OutShapeH`'s lengths.** -/
theorem hs_node6EH_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) :
    Hs c M (node6EH Ti pubC ain yIn own ownY gate) OutShapeH := by
  have hdone := w1a_qLayers2_done
  cases h0 : qSteps2 ({}, false, false) l0Plan with
  | none => rw [h0] at hdone; simp at hdone
  | some p0 =>
    rw [h0, Option.bind_some] at hdone
    cases hf : qLayers2 p0 (List.range' 1 23) with
    | none => rw [hf] at hdone; simp at hdone
    | some pf =>
      rw [hf, Option.map_some, Option.some.injEq, Bool.and_eq_true] at hdone
      dsimp only [node6EH, ridePrefixGH1]
      refine hs_bind_n fun _ ↦ ?_
      refine hs_bind (hs_preRidersG_qshape _) fun st0 hst0 ↦ ?_
      refine hs_bind (hs_layer0RGH1_qshape Ti pubC ain yIn own ownY Bh 3471 3936 _ _ _ st0 gate hst0 h0)
        fun r0 hr0 ↦ ?_
      refine hs_bind (hs_layersHRGH1_qshape Ti pubC ain yIn own ownY Bh 3471 3936 (List.range' 1 23) _ r0.1 r0.2 gate hr0 hf)
        fun r23 hr23 ↦ ?_
      refine hs_bind_n fun _ ↦ ?_
      exact hs_pure ⟨hr23.hspV, hr23.hLk hdone.1, hr23.hWire hdone.2⟩

/-- **`OutShapeH` on the deployed Wave 1A circuit**. -/
theorem outShape_n6H {lay : Lvm.Typed.Lay} (hOk : OkAt c M (famQ6H lay) ⟨nK, 0⟩) (_hg : gateC.val M = 1) :
    OutShapeH (n6H lay ⟨nK, 0⟩).1 :=
  hs_node6EH_shape _ _ _ _ _ _ _ ⟨nK, 0⟩ (famQ6H_parts hOk).1.1

end Lvm6.Node.Fin
