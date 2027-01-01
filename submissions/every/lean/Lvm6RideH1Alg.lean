/-
  Wave 1A 1-rider-per-round riding algebra and doom-calculus rules (`Lvm6.RideH1`).

  Every host round carries at most one rider (`comb1`), every stretch preserves the host stage's own
  degree (`d = 3` on L0/z, `d = 2` on slot), and every stretch splits immediately after its last round
  (`split1Cross`, zero error, zero challenge, zero pause-weight factor).
-/
import LvmE2VSample
import Lvm6FSGroup

set_option autoImplicit false

namespace Lvm6.RideH1

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V
open Polynomial
open scoped ENNReal NNReal

section Char2

variable {F : Type} [Field F] [CharP F 2]

theorem add_add_cancel (a b : F) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem one_add_add_one (a : F) : 1 + a + 1 = a := by
  rw [add_comm (1 : F) a, add_add_cancel]

end Char2

section Families

variable {F : Type} [Field F] {β : Type} {Fm Gm : β → List F → F} {d d' N N' : ℕ}

theorem plain_add (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d N) :
    PlainFamilyF (fun q acc ↦ Fm q acc + Gm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    show Fm q acc + Gm q acc = _
    rw [(hF q acc h).2, (hG q acc h).2]; ring⟩

theorem plain_const_mul (hF : PlainFamilyF Fm d N) (a : F) :
    PlainFamilyF (fun q acc ↦ a * Fm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul a, by
    show a * Fm q acc = _
    rw [(hF q acc h).2]; ring⟩

theorem plain_mono (hF : PlainFamilyF Fm d N) (hd : d ≤ d') (hN : N' ≤ N) :
    PlainFamilyF Fm d' N' := fun q acc h ↦
  ⟨(hF q acc (by omega)).1.mono hd, (hF q acc (by omega)).2⟩

theorem plain_shift (hF : PlainFamilyF Fm d N) (pre : List F) :
    PlainFamilyF (fun q acc ↦ Fm q (pre ++ acc)) d (N - pre.length) := fun q acc h ↦ by
  have h' : (pre ++ acc).length < N := by simp; omega
  have h1 := (hF q (pre ++ acc) h').1
  have h2 := (hF q (pre ++ acc) h').2
  simp only [List.append_assoc] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- Combined single-rider family on a stage: `Fh(acc) + ρ * Fr(pre ++ acc)`. -/
def comb1 (Fh Fr : β → List F → F) (ρ : F) (pre : List F) (q : β) (acc : List F) : F :=
  Fh q acc + ρ * Fr q (pre ++ acc)

theorem comb1_plain {Fh Fr : β → List F → F} {dh dr nh nr : ℕ} {pre : List F}
    (hFh : PlainFamilyF Fh dh nh) (hFr : PlainFamilyF Fr dr nr)
    (hd : dr ≤ dh) (hn : nh ≤ nr - pre.length) (ρ : F) :
    PlainFamilyF (comb1 Fh Fr ρ pre) dh nh :=
  plain_add hFh (plain_const_mul (plain_mono (plain_shift hFr pre) hd hn) ρ)

end Families

section EqPlain

variable {F : Type} [Field F] {β : Type}

/-- Prefix equality factor `∏_{i < |acc|} (1 + r_i + acc_i)`. -/
def eqPre : List F → List F → F
  | [], _ => 1
  | _, [] => 1
  | r :: rs, a :: as => (1 + r + a) * eqPre rs as

theorem eqPre_nil_right (rs : List F) : eqPre rs [] = 1 := by
  cases rs <;> rfl

theorem eqPre_snoc : ∀ (rs acc : List F) (x : F), acc.length < rs.length →
    eqPre rs (acc ++ [x]) = eqPre rs acc * (1 + rs.getD acc.length 0 + x)
  | [], _, _, h => by simp at h
  | r :: rs, [], x, _ => by
    show (1 + r + x) * eqPre rs [] = eqPre (r :: rs) [] * (1 + r + x)
    rw [eqPre_nil_right, eqPre_nil_right]; ring
  | r :: rs, a :: as, x, h => by
    have h' : as.length < rs.length := by simp at h; omega
    show (1 + r + a) * eqPre rs (as ++ [x]) = (1 + r + a) * eqPre rs as * (1 + rs.getD as.length 0 + x)
    rw [eqPre_snoc rs as x h']; ring

/-- Plain form of an equality-mode family: `eqPre r acc * Fm q acc`. -/
def eqPlain (r : List F) (Fm : β → List F → F) (q : β) (acc : List F) : F := eqPre r acc * Fm q acc

theorem eqPlain_nil (r : List F) (Fm : β → List F → F) (q : β) : eqPlain r Fm q [] = Fm q [] := by
  rw [eqPlain, eqPre_nil_right, one_mul]

theorem eqPlain_full (r : List F) (Fm : β → List F → F) (q : β) (pt : List F) :
    eqPlain r Fm q pt = eqPre r pt * Fm q pt := rfl

/-- An equality-mode family at `r` of degree `d` is a plain family of degree `d + 1`. -/
theorem eq_toPlain [CharP F 2] {Fm : β → List F → F} {r : List F} {d : ℕ} (hF : EqFamilyF Fm r d) :
    PlainFamilyF (eqPlain r Fm) (d + 1) r.length := by
  intro q acc h
  obtain ⟨h1, h2⟩ := hF q acc h
  have hg : r.getD acc.length 0 = r[acc.length] := List.getD_eq_getElem _ _ h
  refine ⟨?_, ?_⟩
  · have hm := (PolyLEF.const_mul (PolyLEF.affine (1 + r.getD acc.length 0) (1 : F)) (eqPre r acc)).mul h1
    refine (hm.congr fun x ↦ ?_).mono (by omega)
    show eqPre r acc * (1 + r.getD acc.length 0 + 1 * x) * Fm q (acc ++ [x]) =
      eqPre r (acc ++ [x]) * Fm q (acc ++ [x])
    rw [eqPre_snoc r acc x h, one_mul]
  · show eqPre r acc * Fm q acc =
      eqPre r (acc ++ [0]) * Fm q (acc ++ [0]) + eqPre r (acc ++ [1]) * Fm q (acc ++ [1])
    rw [eqPre_snoc r acc 0 h, eqPre_snoc r acc 1 h, add_zero, one_add_add_one, hg, h2]
    ring

end EqPlain

section Doom

variable {β : Type} {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

theorem join1_escape {g : ℕ} (hg : g ≤ 64) (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (q : β)
    (hq : ¬ (a = Fa q ∧ b = Fb q ∧ R q)) :
    avgE (fun c ↦ indE (powOK g c ∧ (a + e2OfE c * b = Fa q + e2OfE c * Fb q ∧ R q))) ≤ errG g 1 := by
  by_cases hR : R q
  · have hne : (C a + C b * X : E2[X]) ≠ C (Fa q) + C (Fb q) * X := by
      intro h
      have h0 : a = Fa q := by simpa using congrArg (eval 0) h
      have h1 : a + b = Fa q + Fb q := by simpa using congrArg (eval 1) h
      refine hq ⟨h0, ?_, hR⟩
      rw [h0] at h1
      exact add_left_cancel h1
    have hdeg : ∀ u v : E2, (C u + C v * X : E2[X]).natDegree ≤ 1 := fun u v ↦
      natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
        ((natDegree_C_mul_le _ _).trans (by simp))
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape hg hne (hdeg _ _) (hdeg _ _))
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [mul_comm b, mul_comm (Fb q)]
    exact hc.2.1
  · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

/-- Joining draw `G g`: combines host claim `a = Fa` and rider claim `b = Fb` into `a + ρ * b = Fa + ρ * Fb`. -/
noncomputable def join1Spec [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Sample g)
      (Doomed C (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q))
      (fun ρ h ↦ Doomed C (fun q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) h) εmax 0 T :=
  doomE2SampleSpec hst hcard _ (fun ρ q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) (errG g 1)
    (join1_escape hg a b Fa Fb R) he

/-- Immediate subtraction split (zero error, zero challenge): splits combined claim `c` via rider claim `b`. -/
theorem split1Cross (R : β → Prop) (Fh Fr : β → E2) (ρ c b : E2) {h : List Ev}
    (hd : Doomed C (fun q ↦ c = Fh q + ρ * Fr q ∧ R q) h) :
    Doomed C (fun q ↦ c + ρ * b = Fh q ∧ b = Fr q ∧ R q) h :=
  Doomed.mono hd fun q ⟨hH, hB, hR⟩ ↦ ⟨by rw [← hH, ← hB, add_add_cancel], hR⟩

/-- Combined stretch of `m` plain sumcheck rounds at degree `dh` (`count = dh + 1`, grind `g`). -/
noncomputable def stretch1Spec [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    {Fh Fr : β → List E2 → E2} {dh dr nh nr : ℕ}
    (hFh : PlainFamilyF Fh dh nh) (hFr : PlainFamilyF Fr dr nr)
    (hd : dr ≤ dh) {pre : List E2} (hn : nh ≤ nr - pre.length)
    (ρ : E2) {g count : ℕ} (h2 : 2 ≤ count) (hcd : dh ≤ count - 1) (hg : g ≤ 64)
    (he : (L₀ : ℝ≥0∞) * errG g (count - 1) + T ≤ εmax)
    (m : ℕ) (acc : List E2) (claim : E2) (hm : acc.length + m ≤ nh) :
    Spec (sumcheckE2 g claim count (List.replicate m none))
      (Doomed C (fun q ↦ claim = comb1 Fh Fr ρ pre q acc ∧ R q))
      (fun res h ↦ res.1.length = m ∧
        Doomed C (fun q ↦ res.2 = comb1 Fh Fr ρ pre q (acc ++ res.1) ∧ R q) h) εmax T T :=
  sumcheckGSpec hst hcard R (plain_mono (comb1_plain hFh hFr hd hn ρ) hcd le_rfl)
    h2 le_rfl hg he m acc claim hm

end Doom

end Lvm6.RideH1
