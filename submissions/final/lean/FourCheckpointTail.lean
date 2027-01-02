import FourCheckpointInstances
import FourCheckpointPlacement

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal

structure PivotOut where
  sent : List E2
  beta : E2
  value : E2
  carry : E2

def values {n : ℕ} (a : List E2) (i : Fin n) : E2 := a.getD i.val 0

def pivotValue (n : ℕ) (base : E2) (m : List E2) (beta : E2) : E2 :=
  base + ∑ i : Fin n, values m i * beta^(i.val+1)

def pivotWithBase (n : ℕ) (total base : E2) : VerifierProgram PivotOut := do
  let m ← e2Reads n
  let x ← e2Sample 3
  pure ⟨m, x, pivotValue n base m x, total-base⟩

def pivot (split : Bool) (n : ℕ) (total : E2) : VerifierProgram PivotOut :=
  if split then e2Read >>= fun base ↦ pivotWithBase n total base else pivotWithBase n total total

/-- Both the successor functional and the independently carried rider value must hold. -/
def PivotHolds {n : ℕ} (out : PivotOut) (a b : Fin n → E2) (rider : E2) : Prop :=
  out.carry = rider ∧ out.value = (∑ i, values out.sent i * b i) +
    ∑ i, a i * out.beta^(i.val+1)

section Sound
variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

theorem pivot_budget {n : ℕ} (hn : n ≤ 6) : ((1 : ℕ) : ℝ≥0∞) * errG 3 n + 0 ≤ εS := by
  apply errG_le_εS
  have hc : (n : ℚ) ≤ 6 := by exact_mod_cast hn
  unfold grpEps epsS
  norm_num
  linarith

open Classical in
noncomputable def pivotWithBaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (n : ℕ) (a b : β → Fin (n+1) → E2) (rider : β → E2) (total base : E2)
    (bound : ((1 : ℕ) : ℝ≥0∞)*errG 3 (n+1) + T ≤ εS) :
    Spec (pivotWithBase (n+1) total base)
      (Doomed C (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q))
      (fun o hist ↦ o.sent.length = n+1 ∧ o.carry = total - base ∧
        Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q) ∧ R q) hist)
      εS 0 T := by
  unfold pivotWithBase
  refine (e2ReadsSpec (T := 0) hst _ zero_le n).bind' fun m ↦ ?_
  by_cases hm : m.length = n+1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  let out := fun x ↦ (⟨m,x,pivotValue (n+1) base m x,total-base⟩ : PivotOut)
  refine ((doomE2SampleSpec hst hcard
    (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q)
    (fun x q ↦ PivotHolds (out x) (a q) (b q) (rider q) ∧ R q)
    (errG 3 (n+1)) (fun q bad ↦ ?_) bound).mono
    (fun _ hd ↦ hd.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun x ↦ ?_
  · by_cases hr : R q
    · have hbad : total ≠ (∑ i, a q i*b q i) + rider q := fun e ↦ bad ⟨e,hr⟩
      exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1,h.2.1⟩).trans
        (pivot_transfer (by decide : 3 ≤ 64) (a q) (b q) (values m) base total (rider q) hbad)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hr h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact (Spec.ret _).mono (fun _ hd ↦ ⟨hm,rfl,hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
noncomputable def pivotSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (split : Bool) (n : ℕ) (a b : β → Fin (n+1) → E2) (rider : β → E2) (total : E2)
    (bound : ((1 : ℕ) : ℝ≥0∞)*errG 3 (n+1) + T ≤ εS) :
    Spec (pivot split (n+1) total)
      (Doomed C (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q))
      (fun o hist ↦ o.sent.length = n+1 ∧ Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q) ∧ R q) hist)
      εS 0 T := by
  cases split with
  | false =>
    exact (pivotWithBaseSpec hst hcard R n a b rider total total bound).mono
      (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl
  | true =>
    exact (e2ReadSpec (T := 0) hst _ zero_le).bind' fun base ↦
      (pivotWithBaseSpec hst hcard R n a b rider total base bound).mono
        (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl

end Sound
end Lvm6.KBB.Four
