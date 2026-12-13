import Run26
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 80000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB
open scoped NNReal ENNReal

/-- Executable entry. Certified26 proves the full certificate. -/
def candidate : Submission :=
  { XB.submissionOfB vs extract extractor with V := VTw.VwithS vs }

theorem candidate_eq : candidate = XB.submissionOfB vs extract extractor := by
  simp only [candidate, VTw.VwithS_eq, VTw.VwithT_eq]
  rfl

theorem replay_eq : candidate.acc = Wide.run := by
  rw [candidate_eq]
  exact submissionOf_acc vs extract extractor

def SecureWide : Prop :=
  ∀ vk, KS (Rel (candidate.acc vk)) (candidate.V vk) candidate.E candidate.ε candidate.qV

/-- This equivalence does not assert that SecureWide holds. -/
theorem certificate_iff : CertificateR XB.declared6B candidate ↔ SecureWide := by
  refine ⟨fun h => h.secure, ?_⟩
  intro hs
  refine ⟨⟨hs, ?_, computes, ?_⟩, ?_⟩
  · intro vk
    rw [candidate_eq, show (XB.submissionOfB vs extract extractor).δ = 0 from submissionOf_δ vs extract extractor]
    exact complete vs _ rfl rfl rfl vk
  · rw [candidate_eq]
    refine ⟨?_, ?_, show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, limits.2.1⟩
    · rw [show (XB.submissionOfB vs extract extractor).ε = (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε vs extract extractor]
      rfl
    · rw [show (XB.submissionOfB vs extract extractor).δ = 0 from submissionOf_δ vs extract extractor]
      exact zero_le
    · simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]
      omega
  · rw [candidate_eq]
    refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]
      push_cast
      norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]
      omega

end Wide.Front
