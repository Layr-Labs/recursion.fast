-- Specialize the A3b probability decomposition to Focus's actual verifier.
import FocusCombine
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.FocusWire Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme Lvm.T
open scoped NNReal
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Conditional knowledge-soundness reduction. To obtain a certificate one
must supply the interactive potential and the final witness implication. -/
theorem focus_ks (vk : Digest) (roots pin : Pins)
    (R : Digest → Wit → Prop) (E' : Digest → Proof → Log → Option Wit)
    (state : Interactive (pathLabel roots) pin)
    (finish : ∀ L c π, L.length ≤ logCap → ¬FullBad L →
      OpeningGuarantee roots pin L → state.W L < 1 →
      (verify vk c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R (verify vk) E' ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  have hqV := fun H => queries_VSBcompact H vk
  have hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → joint state L < 1 →
      (verify vk c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w := by
    intro L c π len off small
    rw [joint,ite_eq_right off] at small
    obtain ⟨fb,no,ok,lt⟩ := safe (lab:=pathLabel roots) (pin:=pin) len (lt_of_le_of_lt le_self_add small)
    have good : ¬failed (pathLabel roots) pin L := by unfold failed; grind
    exact finish L c π len fb (all_openings len good) (lt_of_le_of_lt le_add_self small)
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => ((verify vk) x.1 x.2).bind fun _ => .ret x
  set n := Q + qVlvm
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    have hret : ((OProg.ret (A.run H) : OProg (Digest × Proof)).queries H).length = 0 := rfl
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    ((verify vk) x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) (2047 / 2^139) :=
    { μ := joint state
      empty := joint_empty state
      step := joint_step state
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * (2047 / 2^139) :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 / 2^139) := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by rw [div_eq_mul_inv,inv_pow]) zero_le)
    _ = ((Q : ℝ≥0) + (qVlvm : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]
#print axioms focus_ks
end Lvm.Bip.FocusTail
