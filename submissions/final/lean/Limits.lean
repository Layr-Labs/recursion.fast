import Static26
import Budget26
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 800000
namespace Wide.Front
open RecursionFast Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Subfield32.Static Wide.Priced
theorem wide_cost (t : ℕ) : cost dec t ≤ 215000000000000 + 8000*t := by
  have hf := cost_frontAllBCwide_le t
  have hl : sizesBCwide.length = 10 := rfl
  rw [hl] at hf
  have hout := cost_nodeOutIRBC t
  have hd : cost descent t ≤ 199000000000000 := by
    rw [cost_fixed _ _ ((fixed_iff _).mp static_checks.2.1)]
    exact static_checks.2.2.2.1
  have e : cost dec t =
      cost frontAllBCwide t + (cost descent t + cost nodeOutIRBC t + 1) + 1 := rfl
  rw [e]
  generalize cost frontAllBCwide t = cf at hf ⊢
  generalize cost descent t = cd at hd ⊢
  generalize cost nodeOutIRBC t = co at hout ⊢
  omega

theorem limits : WF fullIR ∧ extractor.body.size ≤ progCap ∧
    ∀ t, 2^35 + mpwX * t + cost fullIR t + 8 ≤ XB.fuel6B t := by
  refine ⟨?_, programSize static_checks.2.2.2.2, programFuel wide_cost⟩
  have hd : WF descent := (wellFormed_iff _).mp static_checks.1
  have hb : WF dec := ⟨wf_frontAllBCwide, hd, wf_nodeOutIRBC⟩
  exact wf_extIRU3C (wf_dec6 X.descOk6_FDep) (by simp [WF]) hb
end Wide.Front
