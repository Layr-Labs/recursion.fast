import Lvm6QRideTop

/-!
# M-c7l: the riders' end-cell shapes through the layers' gadget

`laysRG`'s generic statement (`laysRG_runs`) carries a fixed circuit invariant `DC`; it cannot say that a rider's
end has *happened*. Here a predicate `F` on the driver cells that every end gadget keeps and that rider `r`'s end
gadget establishes is carried through `endsG` … `laysRG` together with the static fact that `r` ends in the
schedule (`laysR`, a `Bool` over `RideP.endingAt`, checked by `decide`). Applied to the real driver (`drvG`):
the sponge input end's slice point/slice (`20`, `64`), the link's values (`4`), the wiring point (`yVars`), and the
sponge head's `v` (`25`, set by the preamble, kept by every end).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Typed (xVars yVars)
open Lvm6 (Item rep rnd)

variable {τ : Type} {c : Ctx} {M : Mem}

theorem hsA_bindN {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop} (hf : ∀ a, HsA c M (f a) Q) :
    HsA c M (m >>= f) Q := hsA_bind (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) fun a _ ↦ hf a

theorem bor_right {b1 b2 : Bool} (h : (b1 || b2) = true) (h1 : b1 ≠ true) : b2 = true := by
  cases b1 <;> cases b2 <;> simp_all

/-! ## The static schedule facts -/

/-- Rider `r` ends among the stretches `ss`. -/
def endsR (r : Ride.Rider) (ss : List Ride.Stretch) : Bool := ss.any fun s ↦ s.r == r

/-- Rider `r` ends in one of the host rounds `hs` of layer `L`. -/
def roundsR (P : List Ride.Stretch) (r : Ride.Rider) (L : ℕ) (hs : List ℕ) : Bool :=
  hs.any fun h ↦ endsR r (RideP.endingAt P L h)

/-- Rider `r` ends in one of the host layers `Ls` (layer `0` has `8` position rounds, the others `11`). -/
def laysR (P : List Ride.Stretch) (r : Ride.Rider) (Ls : List ℕ) : Bool :=
  Ls.any fun L ↦ roundsR P r L (if L = 0 then List.range 8 else List.range 11)

/-! ## A kept predicate that rider `r`'s end establishes, through the gadgets -/

section Prog

variable (DG : DriverG τ) (F : τ → Prop) (r : Ride.Rider) {gate : Cell}

/-- **Through the ends.** -/
theorem hsA_endsG_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2)
    (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ), (F stC.d ∨ endsR r ss = true) →
      HsA c M (endsG DG z actsC ss a cC stC gate) fun o ↦ F o.2.d
  | [], _, _, _, h => hsA_pure (h.resolve_right (by simp [endsR]))
  | s :: ss, a, cC, stC, h => by
    simp only [endsG]
    by_cases hc : F stC.d ∨ s.r = r
    · refine hsA_bind (P := fun ed ↦ F ed.2) ?_ fun ed hed ↦ hsA_bindN fun c' ↦
        hsA_endsG_prog hkeep hest z actsC ss _ c' _ (Or.inl hed)
      rcases hc with hc | hc
      · exact hkeep _ _ _ _ hc
      · rw [hc]
        exact hest _ _ _
    · have hc1 : ¬ F stC.d := fun h' ↦ hc (Or.inl h')
      have hc2 : (s.r == r) ≠ true := fun h' ↦ hc (Or.inr (beq_iff_eq.1 h'))
      have ht : endsR r ss = true := bor_right (h.resolve_left hc1) hc2
      exact hsA_bindN fun ed ↦ hsA_bindN fun c' ↦ hsA_endsG_prog hkeep hest z actsC ss _ c' _ (Or.inr ht)

/-- **Through one host round.** -/
theorem hsA_roundG_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L h a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ)
    (hc : F stC.d ∨ endsR r (RideP.endingAt P L h) = true) :
    HsA c M (roundG DG z P L h a cC actsC stC gate) fun o ↦ F o.2.2.2.d := by
  unfold roundG
  exact hsA_bindN fun ja ↦ hsA_bindN fun rc ↦
    hsA_bind (hsA_endsG_prog DG F r hkeep hest z ja.2 _ _ _ (bindPtC P L h rc.1 stC) hc) fun ec hec ↦
      hsA_pure hec

/-- **Through the host rounds.** -/
theorem hsA_roundsG_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L : ℕ) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
      (F stC.d ∨ roundsR P r L hs = true) →
      HsA c M (roundsG DG z P L hs a cC actsC stC gate) fun o ↦ F o.2.2.2.d
  | [], _, _, _, _, h => hsA_pure (h.resolve_right (by simp [roundsR]))
  | h0 :: hs, a, cC, actsC, stC, hc => by
    simp only [roundsG]
    by_cases h1 : F stC.d ∨ endsR r (RideP.endingAt P L h0) = true
    · exact hsA_bind (hsA_roundG_prog DG F r hkeep hest z P L h0 a cC actsC stC h1) fun o ho ↦
        hsA_bind (hsA_roundsG_prog hkeep hest z P L hs _ _ _ _ (Or.inl ho)) fun res hres ↦ hsA_pure hres
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : endsR r (RideP.endingAt P L h0) ≠ true := fun h' ↦ h1 (Or.inr h')
      have ht : roundsR P r L hs = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun o ↦
        hsA_bind (hsA_roundsG_prog hkeep hest z P L hs _ _ _ _ (Or.inr ht)) fun res hres ↦ hsA_pure hres

/-- **Through a layer's position rounds.** -/
theorem hsA_roundsPart_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L a : ℕ) (v : C2) (stC : StC τ)
    (hc : F stC.d ∨ roundsR P r L (if L = 0 then List.range 8 else List.range 11) = true) :
    HsA c M (roundsPart DG z P L a v stC gate) fun o ↦ F o.2.2.2.d := by
  unfold roundsPart
  by_cases hL : L = 0
  · rw [if_pos hL] at hc ⊢
    exact hsA_bind (hsA_roundsG_prog DG F r hkeep hest z P L _ _ _ _ _ hc) fun rr hrr ↦
      hsA_bindN fun _ ↦ hsA_pure hrr
  · rw [if_neg hL] at hc ⊢
    exact hsA_roundsG_prog DG F r hkeep hest z P L _ _ _ _ _ hc

/-- **Through a layer's body.** -/
theorem hsA_layBodyR_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (P : List Ride.Stretch)
    (κ L q : ℕ) (claim : ClaimC) (z one : C2) (fs : List C2) (dotG : List C2 → BM C2) (stC : StC τ)
    (hc : F stC.d ∨ roundsR P r L (if L = 0 then List.range 8 else List.range 11) = true) :
    HsA c M (layBodyR DG P κ L q claim gate z one fs dotG stC) fun o ↦ F o.2.d := by
  dsimp only [layBodyR]
  iterate 10 refine hsA_bindN fun _ ↦ ?_
  refine hsA_bind (hsA_roundsPart_prog DG F r hkeep hest z P L _ _ stC hc) fun rr hrr ↦ ?_
  iterate 9 refine hsA_bindN fun _ ↦ ?_
  exact hsA_pure hrr

/-- **Through a layer** (either claim kind; the bad-position branch fails under the gate). -/
theorem hsA_layWR_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (P : List Ride.Stretch)
    (κ L q : ℕ) (claim : ClaimC) (z one : C2) (stC : StC τ) (hone : one.val M = 1) (hg : gate.val M = 1)
    (hc : F stC.d ∨ roundsR P r L (if L = 0 then List.range 8 else List.range 11) = true) :
    ∀ w, HsA c M (layWR DG P κ L q claim gate z one stC w) fun o ↦ F o.2.d
  | .first rl => by
    simp only [layWR]
    exact hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_layBodyR_prog DG F r hkeep hest P κ L q claim z one _ _ stC hc
  | .lt pos β => by
    simp only [layWR]
    by_cases hp : pos.length = 11
    · rw [if_pos hp]
      exact hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_bindN fun _ ↦
        hsA_layBodyR_prog DG F r hkeep hest P κ L q claim z one _ _ stC hc
    · rw [if_neg hp]
      exact hsA_bind (P := fun _ ↦ False) (hsA_failG hone hg) fun _ h ↦ h.elim
  | .ot _ _ => by
    simp only [layWR]
    exact hsA_bind (P := fun _ ↦ False) (hsA_failG hone hg) fun _ h ↦ h.elim

theorem hsA_layerRG_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (P : List Ride.Stretch)
    (κ L q : ℕ) (claim : ClaimC) (stC : StC τ) (hg : gate.val M = 1)
    (hc : F stC.d ∨ roundsR P r L (if L = 0 then List.range 8 else List.range 11) = true) :
    HsA c M (layerRG DG P κ L q claim gate stC) fun o ↦ F o.2.d := by
  unfold layerRG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  exact hsA_layWR_prog DG F r hkeep hest P κ L q claim z one stC hone hg hc _

/-- **Through the host layers**: `F` holds at the end if it held at the start or `r` ends on the way. -/
theorem hsA_laysRG_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (P : List Ride.Stretch) (κ : ℕ)
    (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ), (F stC.d ∨ laysR P r Ls = true) →
      HsA c M (laysRG DG P κ Ls q claim stC gate) fun o ↦ F o.2.d
  | [], _, _, _, h => hsA_pure (h.resolve_right (by simp [laysR]))
  | L :: Ls, q, claim, stC, hc => by
    simp only [laysRG]
    by_cases h1 : F stC.d ∨ roundsR P r L (if L = 0 then List.range 8 else List.range 11) = true
    · exact hsA_bind (hsA_layerRG_prog DG F r hkeep hest P κ L q claim stC hg h1) fun o ho ↦
        hsA_laysRG_prog hkeep hest P κ hg Ls _ o.1 o.2 (Or.inl ho)
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : roundsR P r L (if L = 0 then List.range 8 else List.range 11) ≠ true := fun h' ↦ h1 (Or.inr h')
      have ht : laysR P r Ls = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun o ↦ hsA_laysRG_prog hkeep hest P κ hg Ls _ o.1 o.2 (Or.inr ht)

end Prog

/-! ## The real driver's end gadgets -/

/-- The sponge input end's slice point and slice. -/
abbrev FSp (d : RStC) : Prop := d.enPt.length = 12 + 8 ∧ d.enS.length = 64
/-- The link's values. -/
abbrev FLk (d : RStC) : Prop := d.vals.length = 4
/-- The wiring's point. -/
abbrev FWi (d : RStC) : Prop := d.ry.length = yVars
/-- The sponge head's `v`. -/
abbrev FV (d : RStC) : Prop := d.v.length = 25

section Real

variable {z one : C2} {gate : Cell}

theorem spEnd_est (hone : one.val M = 1) (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (spEndEndG z one ptC dC a gate) fun o ↦ FSp o.2 := by
  unfold spEndEndG
  split
  · split_ifs with h
    · refine hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_pure ?_
      obtain ⟨-, h2, h3⟩ := h
      simp only [List.length_drop] at h2
      refine ⟨?_, by simp [slA]⟩
      simp only [List.length_append, List.length_take, h3]
      omega
    · exact hsA_failE hone hg
  · exact hsA_failE hone hg
  · exact hsA_failE hone hg

theorem link_est (hone : one.val M = 1) (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (linkEndG z one ptC dC a gate) fun o ↦ FLk o.2 := by
  unfold linkEndG
  split_ifs
  · iterate 15 refine hsA_bindN fun _ ↦ ?_
    exact hsA_pure (show FLk _ from rfl)
  · exact hsA_failE hone hg

theorem wire_est (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (aw : ℕ) (hone : one.val M = 1) (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (wireEndG Ti pubC ain yIn own ownY aw z one ptC dC a gate) fun o ↦ FWi o.2 := by
  unfold wireEndG
  split_ifs with h
  · iterate 13 refine hsA_bindN fun _ ↦ ?_
    exact hsA_pure (show FWi _ from h.2.2)
  · exact hsA_failE hone hg

/-- The other end gadgets leave `enPt`, `enS`, `vals`, `ry` and `v` alone; `G` is any predicate of those
five fields. -/
theorem endRG_keep (G : RStC → Prop)
    (hG : ∀ d e : RStC, e.enPt = d.enPt → e.enS = d.enS → e.vals = d.vals → e.ry = d.ry → e.v = d.v → G d → G e)
    (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (r : Ride.Rider) (hr : r ≠ .spEnd ∧ r ≠ .link ∧ r ≠ .wire) (ptC : List C2) (dC : RStC) (a : ℕ) (hd : G dC) :
    HsA c M (endRG Ti pubC ain yIn own ownY aw z one r ptC dC a gate) fun o ↦ G o.2 := by
  have hspL : HsA c M (spLEndG z one ptC dC a gate) fun o ↦ G o.2 := by
    unfold spLEndG
    split_ifs
    · iterate 8 refine hsA_bindN fun _ ↦ ?_
      exact hsA_pure (hG dC _ rfl rfl rfl rfl rfl hd)
    · unfold failE
      exact hsA_bindN fun _ ↦ hsA_pure (hG dC _ rfl rfl rfl rfl rfl hd)
  cases r with
  | zc =>
    simp only [endRG, zcEndG]
    exact hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_pure (hG dC _ rfl rfl rfl rfl rfl hd)
  | wire => exact absurd rfl hr.2.2
  | spL0 => exact hspL
  | spL1 => exact hspL
  | spL2 => exact hspL
  | spL3 => exact hspL
  | spL4 => exact hspL
  | spL5 => exact hspL
  | spEnd => exact absurd rfl hr.1
  | spOut =>
    simp only [endRG]
    unfold spOutEndG
    split_ifs
    · iterate 6 refine hsA_bindN fun _ ↦ ?_
      exact hsA_pure (hG dC _ rfl rfl rfl rfl rfl hd)
    · unfold failE
      exact hsA_bindN fun _ ↦ hsA_pure (hG dC _ rfl rfl rfl rfl rfl hd)
  | link => exact absurd rfl hr.2.1

/-- The four predicates are kept by every end gadget of the real driver. -/
theorem drvG_keep (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (aw : ℕ) (hone : one.val M = 1) (hg : gate.val M = 1) :
    (∀ r' ptC dC a, FSp dC → HsA c M ((drvG Ti pubC ain yIn own ownY aw z one).endG r' ptC dC a gate)
      fun o ↦ FSp o.2) ∧
    (∀ r' ptC dC a, FLk dC → HsA c M ((drvG Ti pubC ain yIn own ownY aw z one).endG r' ptC dC a gate)
      fun o ↦ FLk o.2) ∧
    (∀ r' ptC dC a, FWi dC → HsA c M ((drvG Ti pubC ain yIn own ownY aw z one).endG r' ptC dC a gate)
      fun o ↦ FWi o.2) ∧
    (∀ r' ptC dC a, FV dC → HsA c M ((drvG Ti pubC ain yIn own ownY aw z one).endG r' ptC dC a gate)
      fun o ↦ FV o.2) := by
  have kp : ∀ (G : RStC → Prop), (∀ d e : RStC, e.enPt = d.enPt → e.enS = d.enS → e.vals = d.vals →
      e.ry = d.ry → e.v = d.v → G d → G e) →
      (∀ ptC dC a, G dC → HsA c M (spEndEndG z one ptC dC a gate) fun o ↦ G o.2) →
      (∀ ptC dC a, G dC → HsA c M (linkEndG z one ptC dC a gate) fun o ↦ G o.2) →
      (∀ ptC dC a, G dC → HsA c M (wireEndG Ti pubC ain yIn own ownY aw z one ptC dC a gate) fun o ↦ G o.2) →
      ∀ r' ptC dC a, G dC → HsA c M ((drvG Ti pubC ain yIn own ownY aw z one).endG r' ptC dC a gate)
        fun o ↦ G o.2 := by
    intro G hG h1 h2 h3 r' ptC dC a hd
    show HsA c M (endRG Ti pubC ain yIn own ownY aw z one r' ptC dC a gate) _
    by_cases e1 : r' = .spEnd
    · subst e1; exact h1 ptC dC a hd
    by_cases e2 : r' = .link
    · subst e2; exact h2 ptC dC a hd
    by_cases e3 : r' = .wire
    · subst e3; exact h3 ptC dC a hd
    exact endRG_keep G hG Ti pubC ain yIn own ownY aw r' ⟨e1, e2, e3⟩ ptC dC a hd
  refine ⟨kp FSp (fun d e h1 h2 _ _ _ hd ↦ by
        show e.enPt.length = 12 + 8 ∧ e.enS.length = 64; rw [h1, h2]; exact hd)
      (fun ptC dC a _ ↦ spEnd_est hone hg ptC dC a) ?_ ?_,
    kp FLk (fun d e _ _ h3 _ _ hd ↦ by show e.vals.length = 4; rw [h3]; exact hd) ?_
      (fun ptC dC a _ ↦ link_est hone hg ptC dC a) ?_,
    kp FWi (fun d e _ _ _ h4 _ hd ↦ by show e.ry.length = yVars; rw [h4]; exact hd) ?_ ?_
      (fun ptC dC a _ ↦ wire_est Ti pubC ain yIn own ownY aw hone hg ptC dC a),
    kp FV (fun d e _ _ _ _ h5 hd ↦ by show e.v.length = 25; rw [h5]; exact hd) ?_ ?_ ?_⟩
  all_goals intro ptC dC a hd
  all_goals first
    | (unfold linkEndG
       split_ifs
       · iterate 15 refine hsA_bindN fun _ ↦ ?_
         exact hsA_pure hd
       · exact hsA_failE hone hg)
    | (unfold wireEndG
       split_ifs
       · iterate 13 refine hsA_bindN fun _ ↦ ?_
         exact hsA_pure hd
       · exact hsA_failE hone hg)
    | (unfold spEndEndG
       split
       · split_ifs
         · exact hsA_bindN fun _ ↦ hsA_bindN fun _ ↦ hsA_pure hd
         · exact hsA_failE hone hg
       · exact hsA_failE hone hg
       · exact hsA_failE hone hg)

/-- The preamble sets the sponge head's `v` (`25` cells). -/
theorem hsA_preG_v (q : ℕ) (z : C2) : HsA c M (preG q z) fun d ↦ FV d := by
  dsimp only [preG]
  refine hsA_bind (P := fun hd : SpHeadC ↦ hd.v.length = 25) ?_ fun hd h ↦ hsA_pure h
  unfold spHeadGMulti
  iterate 6 refine hsA_bindN fun _ ↦ ?_
  exact hsA_pure (by simp)

/-- **The riders' end cells after the host layers** of the real driver on `P2`: the sponge input end's, the
link's and the wiring's have run (static: each ends in the schedule), `v` is the preamble's. -/
theorem hsA_laysRG_drv (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (aw : ℕ) (hone : one.val M = 1) (hg : gate.val M = 1) (q : ℕ) (claim : ClaimC)
    (stC : StC RStC) :
    HsA c M (laysRG (drvG Ti pubC ain yIn own ownY aw z one) Ride.P2 18 (List.range 24) q claim stC gate)
      fun o ↦ FSp o.2.d ∧ FLk o.2.d ∧ FWi o.2.d := by
  obtain ⟨k1, k2, k3, -⟩ := drvG_keep (c := c) (M := M) Ti pubC ain yIn own ownY aw hone hg
  exact hsA_and2
    (hsA_laysRG_prog _ FSp .spEnd k1 (fun ptC dC a ↦ spEnd_est hone hg ptC dC a) Ride.P2 18 hg _ q claim stC
      (Or.inr (by decide +kernel)))
    (hsA_and2
      (hsA_laysRG_prog _ FLk .link k2 (fun ptC dC a ↦ link_est hone hg ptC dC a) Ride.P2 18 hg _ q claim stC
        (Or.inr (by decide +kernel)))
      (hsA_laysRG_prog _ FWi .wire k3 (fun ptC dC a ↦ wire_est Ti pubC ain yIn own ownY aw hone hg ptC dC a)
        Ride.P2 18 hg _ q claim stC (Or.inr (by decide +kernel))))

end Real

end Lvm6.QR

#print axioms Lvm6.QR.hsA_laysRG_drv
