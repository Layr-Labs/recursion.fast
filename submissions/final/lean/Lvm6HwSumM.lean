-- New for C12 H+ (task S1): plain sumcheck rounds at `E2` whose carried condition depends on the
-- coordinates already bound (the wiring rounds' mirror frame).
import LvmE2VSample

/-!
# Plain rounds with a prefix-dependent frame

`sumcheckGSpec` carries a fixed side condition `R q` through the rounds. The H+ wiring rounds carry
a frame `Rm q acc` that depends on the bound prefix `acc` of the challenge point: a candidate whose
frame is false at `acc` may make it true at `acc ++ [x]`, but only when `x` is a root of a nonzero
polynomial of degree `≤ d` (`hRm`).

* **`sumcheckGSpecML`**: the rule with `hRm` required only below `N` bound coordinates (the
  coordinates the rounds actually bind).
* **`sumcheckGSpecM`**: the same rule with `hRm` at every prefix.

Each candidate not alive escapes a round through one event: its claim is false and the round
polynomial agrees at the challenge, or its frame is false and the challenge is a root of `hRm`'s
polynomial. The bound is the maximum of the two, `errG g d`, not their sum.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial
open scoped ENNReal

/-- The escape of a plain round's ground challenge when the carried frame depends on the prefix:
a candidate whose next-claim agreement or current frame fails becomes alive (agreement at the
challenge and frame at the extended prefix) with probability `≤ errG g d`. -/
theorem plainGM_escape {g : ℕ} (hg : g ≤ 64) {β : Type} {Fm : β → List E2 → E2} {d N : ℕ}
    (hF : PlainFamilyF Fm d N) (Rm : β → List E2 → Prop) {acc msg : List E2}
    (hacc : acc.length < N) (hd : msg.length - 1 ≤ d) (q : β)
    (hRm : ¬ Rm q acc → ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ d ∧
      ∀ x, Rm q (acc ++ [x]) → P.eval x = 0)
    (hq : ¬ ((∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ Rm q acc)) :
    avgE (fun c ↦ indE (powOK g c ∧
      (polyEvalF msg (e2OfE c) = Fm q (acc ++ [e2OfE c]) ∧ Rm q (acc ++ [e2OfE c])))) ≤
      errG g d := by
  by_cases hR : Rm q acc
  · have hne : ¬ ∀ x, polyEvalF msg x = Fm q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (msgG_escape hg hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLEF.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.2.1
  · obtain ⟨P, hP0, hPd, hPx⟩ := hRm hR
    exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, (hPx _ hc.2.2).trans eval_zero.symm⟩).trans
      (sampleG_escape hg hP0 hPd (natDegree_zero.trans_le (Nat.zero_le d)))

section Gen

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **Plain rounds whose carried frame depends on the bound prefix**, with the frame's escape
`hRm` required only at prefixes shorter than `N`: from doom of `claim = Fm q acc ∧ Rm q acc` to
doom of `final = Fm q (acc ++ point) ∧ Rm q (acc ++ point)`. Each challenge escapes at
`L₀ · errG g d` (one event per candidate: the round polynomial or `hRm`'s polynomial). Lead `T`. -/
noncomputable def sumcheckGSpecML (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {d N : ℕ}
    (Rm : β → List E2 → Prop)
    (hRm : ∀ q acc, acc.length < N → ¬ Rm q acc → ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ d ∧
      ∀ x, Rm q (acc ++ [x]) → P.eval x = 0)
    {Fm : β → List E2 → E2} (hF : PlainFamilyF Fm d N) {count : ℕ} (hc : 2 ≤ count)
    (hcd : count - 1 ≤ d) {g : ℕ} (hg : g ≤ 64) (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) :
    (n : ℕ) → (acc : List E2) → (claim : E2) → acc.length + n ≤ N →
      Spec (sumcheckE2 g claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = Fm q acc ∧ Rm q acc))
        (fun res h ↦ res.1.length = n ∧
          Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ Rm q (acc ++ res.1)) h)
        εmax T T
  | 0, acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E2 × E2) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ Rm q (acc ++ res.1)) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN => by
    refine ((roundSpecE2 (T := 0) hst _ zero_le count hc claim none).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomE2SampleSpec (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ Rm q acc)
        (fun y q ↦ polyEvalF msg y = Fm q (acc ++ [y]) ∧ Rm q (acc ++ [y])) (errG g d)
        (fun q hq ↦ plainGM_escape hg hF Rm (by omega) (by omega) q (hRm q acc (by omega)) hq)
        he).mono
          (fun h (hh : msg.length = count ∧
              RoundSplitF none claim (polyEvalF msg 0) (polyEvalF msg 1) ∧
              Doomed C (fun q ↦ claim = Fm q acc ∧ Rm q acc) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplitF, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      refine (sumcheckGSpecML hst hcard Rm hRm hF hc hcd hg he n (acc ++ [c]) (polyEvalF msg c)
        (by simp; omega)).bind' fun res ↦ ?_
      exact (Spec.ret (c :: res.1, res.2)).mono
        (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Plain rounds whose carried predicate depends on the bound prefix**: a candidate not alive
escapes at most at `errG g d` per round — either its claim is false (the round polynomial) or its
frame `Rm q acc` is false and becomes true only on the roots of a nonzero polynomial of degree
`≤ d` in the next coordinate (`hRm`, at every prefix). Max, not sum: one escape set per candidate.
A frame that is vacuous past `N` (the wiring rounds' mirror frame) does not meet this `hRm` at
length-`N` prefixes; use `sumcheckGSpecML`, or the frame read on `acc.take N`. -/
noncomputable def sumcheckGSpecM (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {d N : ℕ}
    (Rm : β → List E2 → Prop)
    (hRm : ∀ q acc, ¬ Rm q acc → ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ d ∧
      ∀ x, Rm q (acc ++ [x]) → P.eval x = 0)
    {Fm : β → List E2 → E2} (hF : PlainFamilyF Fm d N) {count : ℕ} (hc : 2 ≤ count)
    (hcd : count - 1 ≤ d) {g : ℕ} (hg : g ≤ 64) (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) :
    (n : ℕ) → (acc : List E2) → (claim : E2) → acc.length + n ≤ N →
      Spec (sumcheckE2 g claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = Fm q acc ∧ Rm q acc))
        (fun res h ↦ res.1.length = n ∧
          Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ Rm q (acc ++ res.1)) h)
        εmax T T :=
  sumcheckGSpecML hst hcard Rm (fun q acc _ ↦ hRm q acc) hF hc hcd hg he

end Gen

/-! ## Controls -/

/-- Positive control: a frame that is false at a prefix and becomes true again at exactly one next
coordinate (`acc.sum = 0`: true at `acc ++ [x]` only for `x = acc.sum`, char 2) meets `hRm` at
`d = 1`. -/
theorem hRm_sum_frame (acc : List E2) :
    ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ 1 ∧ ∀ x, (acc ++ [x]).sum = 0 → P.eval x = 0 := by
  refine ⟨X - C acc.sum, X_sub_C_ne_zero _, (natDegree_X_sub_C _).le, fun x hx ↦ ?_⟩
  rw [List.sum_append, List.sum_singleton] at hx
  rw [eval_sub, eval_X, eval_C, ← CharTwo.add_eq_zero.1 hx, sub_self]

/-- Positive control: the frame of `hRm_sum_frame` is not constant (true at `[]`, false at
`[1]`). -/
theorem sum_frame_nonconst : ([] : List E2).sum = 0 ∧ ¬ ([1] : List E2).sum = 0 := by
  simp

/-- Positive control: `sumcheckGSpecM` applies with the prefix-dependent frame `acc.sum = 0`
(the zero family, one round message of two coefficients, degree `1`). -/
theorem sumcheckGSpecM_sum_frame {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}
    {εmax T : ℝ≥0∞} (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) (n : ℕ) (claim : E2) :
    Nonempty (Spec (sumcheckE2 g claim 2 (List.replicate n none))
      (Doomed C (fun _ ↦ claim = 0 ∧ ([] : List E2).sum = 0))
      (fun res h ↦ res.1.length = n ∧ Doomed C (fun _ ↦ res.2 = 0 ∧ ([] ++ res.1).sum = 0) h)
      εmax T T) :=
  ⟨sumcheckGSpecM (N := n) hst hcard (fun _ acc ↦ acc.sum = 0)
    (fun _ acc _ ↦ hRm_sum_frame acc) (Fm := fun _ _ ↦ 0)
    (fun _ _ _ ↦ ⟨PolyLEF.const 1 0, (add_zero 0).symm⟩) le_rfl le_rfl hg he n [] claim
    (by simp)⟩

/-- A nonzero polynomial of degree `≤ 1` over `E2` does not vanish at both `0` and `1`. -/
theorem eq_zero_of_natDegree_le_one_of_eval_zero_one {P : Polynomial E2} (hPd : P.natDegree ≤ 1)
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) : P = 0 := by
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P ({0, 1} : Finset E2)
    (fun x hx ↦ ?_) ?_
  · rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [h0, Finset.mem_singleton.1 hx ▸ h1]
  · rw [Finset.card_pair zero_ne_one]
    omega

/-- Negative control: `hRm` is not vacuous. A frame false at `[]` and true at every one-element
prefix has no nonzero polynomial of degree `≤ 1` vanishing on all of `E2`. -/
theorem not_hRm_nonempty_frame :
    ¬ ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ 1 ∧
      ∀ x : E2, (([] : List E2) ++ [x]) ≠ [] → P.eval x = 0 :=
  fun ⟨P, hP0, hPd, hP⟩ ↦
    hP0 (eq_zero_of_natDegree_le_one_of_eval_zero_one hPd (hP 0 (by simp)) (hP 1 (by simp)))

/-- Control frame of the wiring rounds' shape at `N = 1`: every completion of `acc` to length `1`
has sum `0`. It is a real condition below length `1` and vacuously true past it. -/
def sumCompletionFrame (acc : List E2) : Prop :=
  ∀ rest : List E2, (acc ++ rest).length = 1 → (acc ++ rest).sum = 0

/-- Control on the guard of `sumcheckGSpecML`: the frame `sumCompletionFrame` is false at `[]`,
meets the guarded `hRm` at `N = 1` (with `P = X`), and fails the unguarded one at the length-`1`
prefix `[1]`, past which the frame is vacuously true. -/
theorem hRm_guard_needed :
    ¬ sumCompletionFrame [] ∧
    (∀ acc : List E2, acc.length < 1 → ¬ sumCompletionFrame acc →
      ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ 1 ∧
        ∀ x, sumCompletionFrame (acc ++ [x]) → P.eval x = 0) ∧
    ¬ (∀ acc : List E2, ¬ sumCompletionFrame acc →
      ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ 1 ∧
        ∀ x, sumCompletionFrame (acc ++ [x]) → P.eval x = 0) := by
  refine ⟨fun h ↦ by simpa using h [1] (by simp), fun acc hlt _ ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : acc = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨X, X_ne_zero, natDegree_X.le, fun x hx ↦ by simpa using hx [] (by simp)⟩
  · obtain ⟨P, hP0, hPd, hP⟩ := h [1] fun h ↦ by simpa using h [] (by simp)
    have hv (x : E2) : sumCompletionFrame ([1] ++ [x]) := fun _ hr ↦ by simp at hr
    exact hP0 (eq_zero_of_natDegree_le_one_of_eval_zero_one hPd (hP 0 (hv 0)) (hP 1 (hv 1)))

end Lvm.E2V
