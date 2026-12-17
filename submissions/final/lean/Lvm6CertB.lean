import Lvm6UnionBExtB
set_option autoImplicit false
namespace Lvm6.Cert
open RecursionFast Lvm.T Lvm.X
open Lvm6.XB (EXU3 extXU3 decBOf frontIRB descBc)
open Lvm6.X (decGOf frontIRG)
/-- **The final submission** (P17 + B) with shape B's `S` branch `VSB`. -/
def submissionB (VSB : SProg) : Submission :=
  { submissionOf (VScU3 VSB) (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descBc))
      (extXU3 DD (decGOf frontIRG XG.descG) (decBOf frontIRB descBc)) with
    V := VTw.VwithS (VScU3 VSB) }
/-- The twin changes nothing. -/
theorem submissionB_eq (VSB : SProg) :
    submissionB VSB = submissionOf (VScU3 VSB)
      (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descBc))
      (extXU3 DD (decGOf frontIRG XG.descG) (decBOf frontIRB descBc)) := by
  simp only [submissionB, VTw.VwithS_eq, VTw.VwithT_eq]
  rfl
/-- **The certificate of the final submission** from L1's obligations. -/
theorem certifiedB (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligL1 hB VSB vk) :
    CertificateR declared6 (submissionB VSB) := by
  rw [submissionB_eq]
  exact certifiedFinal VSB hBoff hqB hO
/-- **The certificate of the final submission run at a computable twin** `VSBc = VSB`. -/
theorem certifiedB_of_eq {VSBc VSB : SProg} (he : VSBc = VSB) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligL1 hB VSB vk) :
    CertificateR declared6 (submissionB VSBc) := by
  rw [he]
  exact certifiedB VSB hBoff hqB hO
end Lvm6.Cert
