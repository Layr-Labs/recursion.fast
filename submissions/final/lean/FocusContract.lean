import FocusRecursive
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS
open Lvm6.Cert (VScU4)
open scoped NNReal
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

/-- The two remaining obligations refer to the same machine and the exact log extractor. -/
structure Machine (hb : V.staticOk6 V.base6 = true) (hg : Lvm6.Leaf.Asm.guardLeaf = true) where
  code : XProg
  runs : Computes code (unionExtract hb hg) XB.fuel6B
  fits : code.body.size ≤ progCap

variable {hb : V.staticOk6 V.base6 = true} {hg : Lvm6.Leaf.Asm.guardLeaf = true}
noncomputable def entry (m : Machine hb hg) : Submission :=
  XB.submissionOfB (VScU4 verify) (unionExtract hb hg) m.code

theorem of_machine (m : Machine hb hg) : CertificateR XB.declared6B (entry m) := by
  unfold entry
  let EX := unionExtract hb hg
  let extX := m.code
  have hsz := m.fits
  refine ⟨⟨fun vk => ?_, fun vk => ?_, m.runs, ?_⟩, ?_⟩
  · change KS (Rel ((submissionOf (VScU4 verify) EX extX).acc vk))
      ((submissionOf (VScU4 verify) EX extX).V vk)
      (submissionOf (VScU4 verify) EX extX).E
      (submissionOf (VScU4 verify) EX extX).ε
      (submissionOf (VScU4 verify) EX extX).qV
    rw [submissionOf_acc, submissionOf_ε]
    exact recursive_on hb hg vk
  · rw [show (XB.submissionOfB (VScU4 verify) EX extX).δ = 0 from
      submissionOf_δ (VScU4 verify) EX extX]
    exact complete (VScU4 verify) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU4 verify) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU4 verify) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU4 verify) EX extX).δ = 0 from
        submissionOf_δ (VScU4 verify) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega
#print axioms of_machine
end Lvm6.FocusWire
