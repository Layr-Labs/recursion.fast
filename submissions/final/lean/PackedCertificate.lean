import PackedBundle0308


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open scoped NNReal
set_option maxRecDepth 4000

def candidate (terminal : XIR) : Submission :=
  { XB.submissionOfB succinct (extractor terminal (accV succinct)) (machine terminal) with
    V := verifier }

theorem candidate_eq (terminal : XIR) :
    candidate terminal = XB.submissionOfB succinct (extractor terminal (accV succinct)) (machine terminal) := by
  simp only [candidate, verifier, VTw.VwithS_eq, VTw.VwithT_eq]
  rfl

-- All three premises must be supplied by the packed terminal implementation.
theorem certificate_of_ks (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 793000)
    (sound : ∀ vk, KS (Rel (accV succinct vk)) (Vwith succinct vk)
      (extractor terminal (accV succinct)) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm) :
    CertificateR XB.declared6B (candidate terminal) := by
  rw [candidate_eq]
  set EX := extractor terminal (accV succinct)
  have hc := computes terminal ok (accV succinct)
  have hsz := sizeWithInner terminal size
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · have haccEq : (XB.submissionOfB succinct EX (machine terminal)).acc = accV succinct :=
      acc_eq succinct _ rfl rfl
    have hεEq : (XB.submissionOfB succinct EX (machine terminal)).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
      submissionOf_ε succinct EX (machine terminal)
    rw [haccEq, hεEq]
    exact sound vk
  · rw [show (XB.submissionOfB succinct EX (machine terminal)).δ = 0 from submissionOf_δ succinct EX (machine terminal)]
    exact complete succinct _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB succinct EX (machine terminal)).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε succinct EX (machine terminal)]; rfl,
      by rw [show (XB.submissionOfB succinct EX (machine terminal)).δ = 0 from
        submissionOf_δ succinct EX (machine terminal)]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega
end Packed674.Machine
