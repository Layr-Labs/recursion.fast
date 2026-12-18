import SixCheckpointPosition
import Lvm6Ride
import Lvm6KHead

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal


/-- Pivot on the two A evaluations once the prover's fields have been read. -/
def positionPivot (w p point : List E2) (m : List E2) (v : E2) : VerifierProgram (KClaim E2) :=
  e2Sample gC4 >>= fun beta ↦
  pure ⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
    linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩

def positionTail (w p point : List E2) (v : E2) : VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦ positionPivot w p point m v

def positionCarry (w p point : List E2) (v : E2) : VerifierProgram (KClaim E2 × E2) :=
  e2Reads 3 >>= fun m ↦
  let k := m.getD 2 0
  positionPivot w p point m (v + k) >>= fun next ↦ pure (next, k)

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- The pivot's spec: from a doomed terminal claim `v = Σ_h Ã_h(p) B̃_h(p)` (the tables of `w` at
`t_j = ShatB (Tq q) h j point`) to a doomed next claim on `Tq q`; `β` escapes at `errG gC4 2`. -/
noncomputable def positionPivotSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (w p point : List E2) (hpoint : point.length = h + 3) (m : List E2) (v : E2)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 2 + T ≤ εS) :
    Spec (positionPivot w p point m v)
      (Doomed C (fun q ↦ v = aSumPair (aTabA fun j ↦ ShatB (Tq q) h j point)
        (aTabB w fun j ↦ ShatB (Tq q) h j point) p ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
      (fun beta q ↦ v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)) =
        claimSumB (Tq q) h point (linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)) ∧ R q)
      (errG gC4 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · have hv : v ≠ aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 0 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 0 p +
              aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 1 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 1 p := fun he ↦
            hq ⟨by rw [he, aSumPair, Finset.sum_range_succ, Finset.sum_range_one], hR⟩
          refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
            (quad_escapeG (by norm_num) (aPivot_ne (m0 := m.getD 0 0) (m1 := m.getD 1 0) (c := aC1 p) hv))
          have he := hb.2.1
          rw [aFun_claimSumB] at he
          linear_combination he
        · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind'
      fun beta ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
        (⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
          linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩ : KClaim E2)).mono
      (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩, Doomed.mono hd fun q hq ↦ hq⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl


open Classical in
noncomputable def positionCarrySpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (K : β → E2) (h : ℕ) (w p point : List E2)
    (hpoint : point.length = h + 3) (v : E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 2 + T ≤ εS) :
    Spec (positionCarry w p point v)
      (Doomed C (fun q ↦ v = aSumPair (aTabA fun j ↦ ShatB (Tq q) h j point)
        (aTabB w fun j ↦ ShatB (Tq q) h j point) p + K q ∧ R q))
      (fun r hist ↦ ClaimShapeB h r.1 ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h r.1 ∧
        r.2 = K q ∧ R q) hist) εS 0 T := by
  unfold positionCarry
  refine (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun m ↦ ?_
  let k := m.getD 2 0
  refine ((positionPivotSpec hst hcard (fun q ↦ k = K q ∧ R q) Tq h w p point hpoint m (v + k) hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hk, hr⟩ ↦
      ⟨by rw [← hk, ← hv, add_assoc, CharTwo.add_self_eq_zero, add_zero], hr⟩)
    (fun _ _ hd ↦ hd) le_rfl le_rfl le_rfl).bind' fun next ↦ ?_
  exact Spec.ret (Post := fun (r : KClaim E2 × E2) hist ↦ ClaimShapeB h r.1 ∧ Doomed C
    (fun q ↦ ClaimTrueB (Tq q) h r.1 ∧ r.2 = K q ∧ R q) hist) (next, k)

end Lvm6.KBB.Six
