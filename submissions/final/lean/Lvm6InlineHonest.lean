-- New for v4c R2 (review-F N8, 2026-12-17): honest-witness completeness of the inline plan. The proofs are the final
-- reviewer's (`v4c-run/review-F/probe/Honest.lean`), adopted unchanged apart from docstrings. Not imported by
-- `Solution` (the certificate needs soundness only). Its controls are in the module `Lvm6InlineTest` of scaraven's
-- `2f1c07d8-e9bb-49d8-b946-0345de296a26`, which this package does not ship (the `lean/` file cap).
import Lvm6TySpecP

/-!
# Completeness of inlining: an honest witness passes the inlined relation

* **`Inl.inlineEnts_honest`**: the original relation on `z` gives the inlined relation on `z`, for every list and
  every inline set (accepted or not).
* **`Inl.extendE_honest`**: on such a `z` the extension is the identity.
* **`Ty.wiringRelE_of_E0`**, **`Ty.extE_of_E0`**: the same for the deployed relation `WiringRelE` and the extended
  words `extE`, for every program, layout and inline set.

With `Ty.wiringRelE_congr_inl` this gives: a prover that computes an honest full witness and commits anything at the
inlined words satisfies `TGoodE`. The proof follows the plan's step order (`Good` alone does not imply it).
-/

set_option autoImplicit false

namespace Lvm6.Inl

open Lvm Lvm.Typed

/-- A defining row's relation is the row's sum (its entries are `D`/`W` entries). -/
theorem pf_rel_row {es : List EntT} {x : ℕ} {row : List EntT}
    (hrow : row = (es.filter fun e ↦ e.x == x).reverse) (hok : rowOk row = true) (z' : ℕ → FK) :
    relL es z' x = (row.map fun e ↦ e.c * FE2.ofK (z' e.y)).sum := by
  have hm : ∀ o, matL es o z' x = (row.map fun e ↦ if e.o = o then e.c * FE2.ofK (z' e.y) else 0).sum := by
    intro o
    rw [aux_matL, hrow, ← aux_sum_row x]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    by_cases h1 : e.x = x <;> by_cases h2 : e.o = o <;> simp [h1, h2]
  have ho : ∀ e ∈ row, e.o = 2 ∨ e.o = 3 := by
    intro e he
    have := List.all_eq_true.mp hok e he
    simpa [Bool.or_eq_true, beq_iff_eq] using this
  have h01 : ∀ o, o = 0 ∨ o = 1 → matL es o z' x = 0 := by
    intro o hO
    rw [hm o]
    refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := ho e he
    have hne : e.o ≠ o := by omega
    simp [hne]
  have h23 : matL es 2 z' x + matL es 3 z' x = (row.map fun e ↦ e.c * FE2.ofK (z' e.y)).sum := by
    rw [hm 2, hm 3, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    rcases ho e he with h | h <;> simp [h]
  unfold relL
  rw [h01 0 (Or.inl rfl), h01 1 (Or.inr rfl), zero_mul, zero_add, h23]

/-- A defining row that holds, solved for the word it defines. -/
theorem pf_row_def {row : List EntT} {w : ℕ} {k : Bool} {z : ℕ → FK} (hdl : defLimb row w = some k)
    (hsum : (row.map fun e ↦ e.c * FE2.ofK (z e.y)).sum = 0) :
    z w = (row.map fun e ↦ if e.y = w then 0 else limb e.c k * z e.y).sum := by
  have h0 : (row.map fun e ↦ limb e.c k * z e.y).sum = 0 := by
    have := congrArg (fun a ↦ limb a k) hsum
    simp only [aux_limb_sum, aux_limb_mul_ofK] at this
    rw [this]; cases k <;> rfl
  have hsplit : (row.map fun e ↦ limb e.c k * z e.y).sum =
      ((row.filter fun e ↦ e.y == w).map fun e ↦ limb e.c k * z e.y).sum +
        (row.map fun e ↦ if e.y = w then 0 else limb e.c k * z e.y).sum := by
    rw [aux_sum_filter, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    by_cases h : e.y = w <;> simp [h]
  have hone : ((row.filter fun e ↦ e.y == w).map fun e ↦ limb e.c k * z e.y).sum = z w := by
    unfold defLimb at hdl
    split at hdl
    · rename_i e he
      have hy : e.y = w := by
        have : e ∈ row.filter fun e ↦ e.y == w := by rw [he]; exact List.mem_singleton_self e
        simpa using (List.mem_filter.mp this).2
      rw [he]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hy]
      have hc : e.c = unitL k := by
        split at hdl
        · rename_i h; cases hdl; exact h
        · split at hdl
          · rename_i _ h; cases hdl; exact h
          · cases hdl
      rw [hc, aux_limb_unit, one_mul]
    · cases hdl
  rw [hsplit, hone] at h0
  exact CharTwo.add_eq_zero.mp h0

/-- Every form of `D` evaluates on `z` to the word it defines. -/
def HInv (z : ℕ → FK) (D : DMap) : Prop := ∀ w f, D w = some f → evalF f z = z w

/-- Forms that evaluate to their words extend nothing. -/
theorem pf_extendD_eq {z : ℕ → FK} {D : DMap} (h : HInv z D) : extendD D z = z := by
  funext y
  unfold extendD
  rcases hd : D y with _ | f
  · rfl
  · exact h y f hd

/-- Every defining row of `rows` holds on `z`, solved for the defined word. -/
def RowsHonest (rows : Array (List EntT)) (z : ℕ → FK) : Prop :=
  ∀ x w k, rowOk (rows.getD x []) = true → defLimb (rows.getD x []) w = some k →
    z w = ((rows.getD x []).map fun e ↦ if e.y = w then 0 else limb e.c k * z e.y).sum

/-- One plan step keeps `HInv` on an honest `z`. -/
theorem pf_step {rows : Array (List EntT)} {src : ℕ → Option YSrc} {z : ℕ → FK} (hr : RowsHonest rows z)
    {s s' : PSt} {it : InlIt} (hs : HInv z (dOf s.D)) (h : stepP rows src (some s) it = some s') :
    HInv z (dOf s'.D) := by
  obtain ⟨k, hk, hok, hnone, hsrc, hw, hx, rfl⟩ := stepP_some h
  intro w f hf
  have hget : ∀ y, dOf (s.D.set! it.2.1 (some (expandF (dOf s.D) (othersF (rows.getD it.1 []) it.2.1 k)))) y =
      if y = it.2.1 then some (expandF (dOf s.D) (othersF (rows.getD it.1 []) it.2.1 k)) else dOf s.D y := by
    intro y
    simp only [dOf, aux_getD_set, hw, and_true]
  have hf' : dOf (s.D.set! it.2.1 (some (expandF (dOf s.D) (othersF (rows.getD it.1 []) it.2.1 k)))) w =
      some f := hf
  rw [hget] at hf'
  split at hf'
  · rename_i hwe
    subst hwe
    cases hf'
    rw [evalF_expandF, pf_extendD_eq hs, aux_sum_filterMap_others]
    exact (hr _ _ _ hok hk).symm
  · exact hs w f hf'

/-- The plan's fold keeps `HInv` on an honest `z`. -/
theorem pf_fold {rows : Array (List EntT)} {src : ℕ → Option YSrc} {z : ℕ → FK} (hr : RowsHonest rows z)
    (l : List InlIt) : ∀ (o : Option PSt), (∀ s0, o = some s0 → HInv z (dOf s0.D)) →
      ∀ s, l.foldl (stepP rows src) o = some s → HInv z (dOf s.D) := by
  induction l with
  | nil => intro o ho s h; exact ho s h
  | cons a l ih =>
    intro o ho s h
    rw [List.foldl_cons] at h
    refine ih (stepP rows src o a) ?_ s h
    intro s1 h1
    cases o with
    | none => simp [stepP] at h1
    | some s0 => exact pf_step hr (ho s0 rfl) h1

/-- The rows of a list whose relation holds on `z` are honest. -/
theorem pf_rowsHonest {es : List EntT} {z : ℕ → FK} (h : RelL es z) (S : Array Bool) :
    RowsHonest (rowsArr S es) z := by
  intro x w k hok hdl
  rw [rowsArr_spec] at hok hdl ⊢
  by_cases hS : S.getD x false = true
  · simp only [hS, ↓reduceIte] at hok hdl ⊢
    exact pf_row_def hdl ((pf_rel_row rfl hok z).symm.trans (h x))
  · simp [hS, defLimb] at hdl

/-- **An accepted plan's forms evaluate, on a vector satisfying the original relation, to the defined words.** -/
theorem plan_honest {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt} {z : ℕ → FK}
    {Da : Array (Option LinF)} {Sa : Array Bool} (h : plan es src inl = some (Da, Sa)) (hz : RelL es z) :
    HInv z (dOf Da) := by
  unfold plan planR at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i s hs
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine pf_fold (pf_rowsHonest hz _) inl _ (fun s0 h0 ↦ ?_) s hs
        cases h0
        intro w f hf
        simp only [dOf, aux_getD_replicate] at hf
        cases hf
      · cases h

/-- **Honest extension is the identity**: on a vector satisfying the original relation, `extendE` changes nothing. -/
theorem extendE_honest (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z : ℕ → FK)
    (hz : RelL es z) : extendE es src inl z = z := by
  unfold extendE
  split
  · rfl
  · rename_i D S hp
    exact pf_extendD_eq (plan_honest hp hz)

/-- **Honest-witness completeness of inlining**: the original relation on `z` gives the inlined relation on `z`,
for every list and every inline set. -/
theorem inlineEnts_honest (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z : ℕ → FK)
    (hz : RelL es z) : RelL (inlineEnts es src inl) z := by
  unfold inlineEnts
  split
  · exact hz
  · rename_i D S hp
    intro x
    by_cases hx : S.getD x false = true
    · have hnil : ∀ o, matL (substEnts (dOf D) (fun x ↦ S.getD x false) es) o z x = 0 := by
        intro o
        have hf : ((substEnts (dOf D) (fun x ↦ S.getD x false) es).filter fun e ↦ e.o == o && e.x == x) = [] := by
          refine List.filter_eq_nil_iff.mpr fun e he ↦ ?_
          unfold substEnts at he
          obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.mp he
          have hS0 : S.getD e₀.x false = false := by simpa using (List.mem_filter.mp he₀).2
          have hex : e.x = e₀.x := by
            unfold substE at he
            rcases hd : dOf D e₀.y with _ | f
            · rw [hd] at he
              rw [List.mem_singleton.mp he]
            · rw [hd] at he
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
              rfl
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro _ hxe
          rw [hex] at hxe
          rw [hxe, hx] at hS0
          cases hS0
        unfold matL
        rw [hf]
        rfl
      unfold relL
      simp only [hnil, mul_zero, add_zero]
    · have hx' : (fun x ↦ S.getD x false) x = false := by simpa using hx
      have hE := pf_extendD_eq (plan_honest hp hz)
      have := hz x
      unfold relL at this ⊢
      simp only [matL_substEnts (dOf D) (fun x ↦ S.getD x false) es _ z hx', hE]
      exact this

end Lvm6.Inl

namespace Lvm6.Ty

open Lvm Lvm.Typed

/-- **Completeness of the deployed inlined relation**: the relation before inlining on `z` gives `WiringRelE` on
`z`, for every program, layout and inline set. -/
theorem wiringRelE_of_E0 {Q : Lvm.Loop.Program} {lay : Lay} {z : ℕ → FK} (h : WiringRelE0 Q lay z) :
    WiringRelE Q lay z := fun x ↦
  Inl.inlineEnts_honest (entsR Q lay) (ysrcL lay.yregs) lay.inl z
    (fun x ↦ by rw [← relE0_eq_relL]; exact h x) x

/-- And the extended words of such a `z` are `z` itself. -/
theorem extE_of_E0 {Q : Lvm.Loop.Program} {lay : Lay} {z : ℕ → FK} (h : WiringRelE0 Q lay z) :
    extE Q lay z = z :=
  Inl.extendE_honest (entsR Q lay) (ysrcL lay.yregs) lay.inl z (fun x ↦ by rw [← relE0_eq_relL]; exact h x)

end Lvm6.Ty
