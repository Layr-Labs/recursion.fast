-- New for R7 (typed riders): round families under sums, and the normalized pack rounds carrying an alive predicate.
-- Generic: no Keccak, no typed relation. Used by the A-layers of shape B (`Lvm6KMultiLayerB`) to run a second
-- sumcheck in the rounds of the first.
import Lvm6KPack

/-!
# Round families under sums (`Lvm6RideFam`)

Two sumchecks ride the same rounds when their claims are joined by a scalar drawn after both are fixed. The rounds'
doom rules (`packGNSpec`, `sumcheckGSpec`) take one family, so the joined claim must be a family again:

* `eqFamilyF_add`, `eqFamilyF_smul`, `plainFamilyF_add`, `plainFamilyF_smul`: families are closed under sums and
  under a factor fixed per candidate;
* `eqFamilyF_const`: a waiting claim is an equality family at every point (characteristic two);
* `eqFamilyF_prefix`: an equality family at `r ++ s` is one at `r`;
* `eqFamilyF_tail`: past the challenges `pre`, an equality family at `r` times the weight of the coordinates bound
  since is a plain family of one more degree (the zerocheck's last coordinates ride plain rounds);
* `plainFamilyF_shift`, `plainFamilyF_mono`: a plain family past some challenges, on fewer rounds;
* `packGNSpecA`: `packGNSpec` with a predicate of the challenges so far (the zero test's first coordinates are the
  challenges of rounds that run anyway). A candidate is charged once a challenge: for its message if that is wrong,
  else for the predicate.
-/

set_option autoImplicit false

namespace Lvm6.KPack

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.E2T
open scoped ENNReal

section Fam

variable {F : Type} [Field F] {β : Type}

theorem eqFamilyF_add {Fm Gm : β → List F → F} {r : List F} {d : ℕ}
    (hF : EqFamilyF Fm r d) (hG : EqFamilyF Gm r d) :
    EqFamilyF (fun q acc ↦ Fm q acc + Gm q acc) r d := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    have h1 := (hF q acc h).2
    have h2 := (hG q acc h).2
    beta_reduce
    linear_combination h1 + h2⟩

theorem eqFamilyF_smul (c : β → F) {Fm : β → List F → F} {r : List F} {d : ℕ} (hF : EqFamilyF Fm r d) :
    EqFamilyF (fun q acc ↦ c q * Fm q acc) r d := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul (c q), by
    have h1 := (hF q acc h).2
    beta_reduce
    linear_combination c q * h1⟩

/-- A waiting claim is an equality family at every point (characteristic two: `(1 + r)·k + r·k = k`). -/
theorem eqFamilyF_const [CharP F 2] (k : β → F) (r : List F) (d : ℕ) : EqFamilyF (fun q _ ↦ k q) r d :=
  fun q acc _ ↦ ⟨PolyLEF.const d (k q), by
    have h2 : r[acc.length] * k q + r[acc.length] * k q = 0 := CharTwo.add_self_eq_zero _
    beta_reduce
    linear_combination -h2⟩

/-- An equality family at `r ++ s` is one at `r`. -/
theorem eqFamilyF_prefix {Fm : β → List F → F} {r s : List F} {d : ℕ} (hF : EqFamilyF Fm (r ++ s) d) :
    EqFamilyF Fm r d := fun q acc h ↦ by
  have h' : acc.length < (r ++ s).length := by rw [List.length_append]; omega
  have := hF q acc h'
  rwa [List.getElem_append_left h] at this

/-- Two families that agree on at most `r.length` challenges are equality families together. -/
theorem eqFamilyF_congr {Fm Gm : β → List F → F} {r : List F} {d : ℕ} (hF : EqFamilyF Fm r d)
    (hfg : ∀ q acc, acc.length ≤ r.length → Gm q acc = Fm q acc) : EqFamilyF Gm r d := fun q acc h ↦ by
  have hs : ∀ x, Gm q (acc ++ [x]) = Fm q (acc ++ [x]) := fun x ↦
    hfg q _ (by rw [List.length_append, List.length_singleton]; omega)
  refine ⟨(hF q acc h).1.congr fun x ↦ (hs x).symm, ?_⟩
  rw [hfg q acc h.le, hs, hs]
  exact (hF q acc h).2

theorem plainFamilyF_add {Fm Gm : β → List F → F} {d N : ℕ}
    (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d N) :
    PlainFamilyF (fun q acc ↦ Fm q acc + Gm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    have h1 := (hF q acc h).2
    have h2 := (hG q acc h).2
    beta_reduce
    linear_combination h1 + h2⟩

theorem plainFamilyF_smul (c : β → F) {Fm : β → List F → F} {d N : ℕ} (hF : PlainFamilyF Fm d N) :
    PlainFamilyF (fun q acc ↦ c q * Fm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul (c q), by
    have h1 := (hF q acc h).2
    beta_reduce
    linear_combination c q * h1⟩

theorem plainFamilyF_mono {Fm : β → List F → F} {d d' N N' : ℕ} (hF : PlainFamilyF Fm d N) (hd : d ≤ d')
    (hN : N' ≤ N) : PlainFamilyF Fm d' N' := fun q acc h ↦
  ⟨(hF q acc (h.trans_le hN)).1.mono hd, (hF q acc (h.trans_le hN)).2⟩

/-- The zero family is a plain family. -/
theorem plainFamilyF_zero (d N : ℕ) : PlainFamilyF (fun (_ : β) (_ : List F) ↦ (0 : F)) d N :=
  fun _ _ _ ↦ ⟨PolyLEF.const d 0, (add_zero 0).symm⟩

/-- A plain family past the challenges `pre`. -/
theorem plainFamilyF_shift {Fm : β → List F → F} {d N : ℕ} (pre : List F) (hF : PlainFamilyF Fm d N) :
    PlainFamilyF (fun q acc ↦ Fm q (pre ++ acc)) d (N - pre.length) := fun q acc h ↦ by
  have h' : (pre ++ acc).length < N := by rw [List.length_append]; omega
  have := hF q (pre ++ acc) h'
  simpa only [List.append_assoc] using this

private theorem eqEvalF_cons' (a b : F) (x y : List F) :
    eqEvalF (a :: x) (b :: y) = (1 + a + b) * eqEvalF x y := by
  unfold eqEvalF
  rw [List.zipWith_cons_cons, ← List.prod_eq_foldl, ← List.prod_eq_foldl, List.prod_cons]

theorem eqEvalF_nil_right (l : List F) : eqEvalF l [] = 1 := by simp [eqEvalF]

/-- One more coordinate of `eq`: the weight of `acc ++ [x]` against a longer point. -/
theorem eqEvalF_snoc : ∀ (l acc : List F) (x : F) (h : acc.length < l.length),
    eqEvalF l (acc ++ [x]) = eqEvalF l acc * (1 + l[acc.length] + x)
  | [], _, _, h => absurd h (by simp)
  | a :: l, [], x, _ => by
    rw [List.nil_append, eqEvalF_cons', eqEvalF_nil_right, eqEvalF_nil_right]
    simp
  | a :: l, b :: acc, x, h => by
    have h' : acc.length < l.length := by simpa using h
    rw [List.cons_append, eqEvalF_cons', eqEvalF_cons', eqEvalF_snoc l acc x h']
    simp only [List.length_cons, List.getElem_cons_succ]
    ring

/-- **An equality family on plain rounds**: past the challenges `pre`, with the weight of the bound coordinates put
back, it is a plain family of one more degree. -/
theorem eqFamilyF_tail [CharP F 2] {Fm : β → List F → F} {r : List F} {d : ℕ} (hF : EqFamilyF Fm r d)
    (pre : List F) :
    PlainFamilyF (fun q acc ↦ eqEvalF (r.drop pre.length) acc * Fm q (pre ++ acc)) (d + 1)
      (r.length - pre.length) := by
  intro q acc hacc
  have hlt : (pre ++ acc).length < r.length := by rw [List.length_append]; omega
  have hl' : acc.length < (r.drop pre.length).length := by rw [List.length_drop]; exact hacc
  obtain ⟨hp, hs⟩ := hF q (pre ++ acc) hlt
  have hidx : (r.drop pre.length)[acc.length] = r[(pre ++ acc).length] := by
    simp [List.getElem_drop, List.length_append]
  have hsn : ∀ x, eqEvalF (r.drop pre.length) (acc ++ [x]) =
      eqEvalF (r.drop pre.length) acc * (1 + r[(pre ++ acc).length] + x) := fun x ↦ by
    rw [eqEvalF_snoc _ _ _ hl', hidx]
  refine ⟨?_, ?_⟩
  · refine PolyLEF.congr (f := fun x ↦ (eqEvalF (r.drop pre.length) acc *
      ((1 + r[(pre ++ acc).length]) + 1 * x)) * Fm q (pre ++ acc ++ [x])) ?_ fun x ↦ ?_
    · exact (PolyLEF.mul (PolyLEF.const_mul (PolyLEF.affine _ _) _) hp).mono (by omega)
    · beta_reduce
      rw [hsn, List.append_assoc]
      ring
  · have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
    beta_reduce
    rw [hsn, hsn, ← List.append_assoc, ← List.append_assoc]
    linear_combination eqEvalF (r.drop pre.length) acc * hs -
      (eqEvalF (r.drop pre.length) acc * Fm q (pre ++ acc ++ [1])) * h2

end Fam

/-- A larger degree costs more: `errG g d ≤ errG g d'`. -/
theorem errG_mono (g : ℕ) {d d' : ℕ} (h : d ≤ d') : errG g d ≤ errG g d' := by
  unfold errG
  gcongr

/-- **A join scalar's escape**: `a + c·z = 0` at an accepted challenge `c`, when `a` and `z` do not both vanish (a
nonzero polynomial of degree 1 in `c`). -/
theorem joinG_escape {g : ℕ} (hg : g ≤ 64) {a z : E2} (h : ¬ (a = 0 ∧ z = 0)) :
    avgE (fun c ↦ indE (powOK g c ∧ a + e2OfE c * z = 0)) ≤ errG g 1 := by
  have hne : (Polynomial.C a + Polynomial.C z * Polynomial.X : Polynomial E2) ≠ 0 := by
    intro he
    have h0 : a = 0 := by simpa using congrArg (Polynomial.eval 0) he
    have h1 : a + z = 0 := by simpa using congrArg (Polynomial.eval 1) he
    exact h ⟨h0, by rw [h0, zero_add] at h1; exact h1⟩
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hne (q := 0)
      (Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_C _).trans_le (by norm_num))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))) (by simp))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero]
  linear_combination hc.2

/-! ## Pack rounds that carry an alive predicate -/

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- `packGNSpec` with a predicate `A` of the challenges so far, each challenge escaping `A` at `errG g d` at most. -/
noncomputable def packGNSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {Fm : β → List E2 → E2} {r : List E2} {d : ℕ} (hF : EqFamilyF Fm r d) (hd : 2 ≤ d) {g : ℕ}
    (hg : g ≤ 64) (A : List E2 → β → Prop)
    (hA : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (powOK g c ∧ A (acc ++ [e2OfE c]) q)) ≤ errG g d)
    (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) :
    (rs acc : List E2) → (value : E2) → rs = r.drop acc.length →
      Spec (packRoundsN g rs value)
        (Doomed C (fun q ↦ value = Fm q acc ∧ A acc q ∧ R q))
        (fun res h ↦ res.2.length = rs.length ∧
          Doomed C (fun q ↦ res.1 = Fm q (acc ++ res.2) ∧ A (acc ++ res.2) q ∧ R q) h) εmax T T
  | [], acc, value, _ =>
    (Spec.ret (Post := fun (res : E2 × List E2) h ↦ res.2.length = 0 ∧
        Doomed C (fun q ↦ res.1 = Fm q (acc ++ res.2) ∧ A (acc ++ res.2) q ∧ R q) h) (value, [])).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, value, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpecE2 (T := 0) hst _ zero_le 3 (by norm_num) value (some rk)).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = 3 ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = 3
    · refine ((doomE2SampleSpec (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ A acc q ∧ R q)
        (fun y q ↦ polyEvalF msg y = Fm q (acc ++ [y]) ∧ A (acc ++ [y]) q ∧ R q) (errG g d)
        (fun q hq ↦ by
          by_cases hall : ∀ x, polyEvalF msg x = Fm q (acc ++ [x])
          · by_cases hR : R q
            · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1⟩).trans
                (hA acc q fun ha ↦ hq ⟨hall, ha, hR⟩)
            · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2.2).trans
                ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
          · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.1, trivial⟩).trans
              (eqfG_escape hg hF (fun _ ↦ True) hlt (by omega) q fun h ↦ hall h.1)) he).mono
          (fun h (hh : msg.length = 3 ∧
              RoundSplitF (some rk) value (polyEvalF msg 0) (polyEvalF msg 1) ∧
              Doomed C (fun q ↦ value = Fm q acc ∧ A acc q ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hAq, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplitF, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hAq, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      refine (packGNSpecA hst hcard R hF hd hg A hA he rs (acc ++ [c]) (polyEvalF msg c) ?_).bind'
        fun res ↦ ?_
      · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
        rfl
      · exact (Spec.ret (res.1, c :: res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Control of `packGNSpecA`: at the trivial predicate it is `packGNSpec`'s statement (nothing is added to a
candidate's charge). -/
noncomputable def packGNSpecA_true (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {Fm : β → List E2 → E2} {r : List E2} {d : ℕ} (hF : EqFamilyF Fm r d) (hd : 2 ≤ d) {g : ℕ}
    (hg : g ≤ 64) (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) (rs acc : List E2) (value : E2)
    (hrs : rs = r.drop acc.length) :
    Spec (packRoundsN g rs value)
      (Doomed C (fun q ↦ value = Fm q acc ∧ R q))
      (fun res h ↦ res.2.length = rs.length ∧
        Doomed C (fun q ↦ res.1 = Fm q (acc ++ res.2) ∧ R q) h) εmax T T :=
  (packGNSpecA hst hcard R hF hd hg (fun _ _ ↦ True)
    (fun _ _ hn ↦ absurd trivial hn) he rs acc value hrs).mono
    (fun _ h ↦ Doomed.mono h fun _ hq ↦ ⟨hq.1, hq.2.2⟩)
    (fun _ _ h ↦ ⟨h.1, Doomed.mono h.2 fun _ hq ↦ ⟨hq.1, trivial, hq.2⟩⟩) le_rfl le_rfl le_rfl

end Doom

end Lvm6.KPack
