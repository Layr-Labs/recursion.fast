import Lvm6AsmRing

/-! A terminal combiner for ordinary scalar defects and two ring-switch defects.
    The two maps use disjoint eight-dimensional blocks of the 16 by 16 matrix.
    Each ordinary defect after the first occupies its own coordinate of the affine shift.
    Only the first ordinary defect, the OOD opening, occupies the constant term. -/

namespace TerminalClaimCombiner
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- In each fiber of a nonzero linear form, deleting one pivot coordinate is injective. -/
theorem affine_fiber {m : ℕ} {c : Fin m → F} (hc : c ≠ 0) (a : F) :
    #{h : Fin m → F | ∑ b, h b * c b = a} ≤ Fintype.card F ^ (m - 1) := by
  classical
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hc
  refine (Finset.card_le_card_of_injOn (fun (h : Fin m → F) (b : {b // b ≠ b₀}) ↦ h b)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans ?_
  · intro h₁ hh₁ h₂ hh₂ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh₁ hh₂
    funext b
    by_cases hb : b = b₀
    · subst hb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hh₁ hh₂
      have hrest : ∑ x ∈ Finset.univ.erase b, h₁ x * c x =
          ∑ x ∈ Finset.univ.erase b, h₂ x * c x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [show h₁ x = h₂ x from congrFun he ⟨x, (Finset.mem_erase.mp hx).1⟩]
      have h' : h₁ b * c b = h₂ b * c b := by linear_combination hh₁ - hh₂ - hrest
      exact mul_right_cancel₀ hb₀ h'
    · exact congrFun he ⟨b, hb⟩
  · rw [Finset.card_univ, Fintype.card_fun]
    refine Nat.pow_le_pow_right Fintype.card_pos (le_of_eq ?_)
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

theorem twisted_fiber [CharP F 2] {m : ℕ} (t : ℕ) {c : Fin m → F} (hc : c ≠ 0) (a : F) :
    #{g : Fin m → F | ∑ b, g b ^ 2 ^ t * c b = a} ≤ Fintype.card F ^ (m - 1) := by
  refine (Finset.card_le_card_of_injOn (fun g b ↦ g b ^ 2 ^ t) ?_ ?_).trans (affine_fiber hc a)
  · intro g hg
    simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hg
  · intro g₁ _ g₂ _ h
    funext b
    exact iterateFrobenius_inj F 2 t (congrFun h b)

abbrev V (F : Type*) := Fin 16 → F
abbrev Mat (F : Type*) := Fin 16 → Fin 16 → F

/-- With a block-diagonal matrix of Frobenius pairings, this computes both ring-switch
    defects and every ordinary defect. -/
def row (t : Fin 16 → ℕ) (A : Mat F) (b g : V F) (i : Fin 16) : F :=
  b i + ∑ j, g j ^ 2 ^ (t i) * A i j

def combine (t : Fin 16 → ℕ) (A : Mat F) (b : V F) (c : F) (f g : V F) : F :=
  c + ∑ i, f i * row t A b g i

omit [Field F] [DecidableEq F] in
private theorem split_count (P : V F → V F → Prop) [∀ f g, Decidable (P f g)] :
    #{fg : V F × V F | P fg.1 fg.2} = ∑ g, #{f | P f g} := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]

private theorem outer (t : Fin 16 → ℕ) (A : Mat F) (b g : V F) (c : F)
    (h : row t A b g ≠ 0) :
    #{f : V F | combine t A b c f g = 0} ≤ Fintype.card F ^ 15 := by
  refine (Finset.card_le_card fun f hf ↦ ?_).trans (affine_fiber h (-c))
  have hx : c + ∑ i, f i * row t A b g i = 0 := (Finset.mem_filter.mp hf).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  linear_combination hx

omit [Field F] [DecidableEq F] in
private theorem scale_count (n : ℕ) :
    (∑ _g : V F, n) = Fintype.card F ^ 16 * n := by
  simp

/-- Every stack outside the OOD pin has a nonzero constant defect. -/
theorem nonzero_constant (t : Fin 16 → ℕ) (A : Mat F) (b : V F) {c : F} (hc : c ≠ 0) :
    #{fg : V F × V F | combine t A b c fg.1 fg.2 = 0} ≤ Fintype.card F ^ 31 := by
  rw [split_count (fun f g ↦ combine t A b c f g = 0)]
  have bound (g : V F) : #{f : V F | combine t A b c f g = 0} ≤ Fintype.card F ^ 15 := by
    by_cases h : row t A b g = 0
    · simp [combine, h, hc]
    · exact outer t A b g c h
  refine (Finset.sum_le_sum fun g _ ↦ bound g).trans_eq ?_
  rw [scale_count (F := F), ← pow_add]

/-- A false ring claim contributes a nonzero row to the matrix. The same outer bound
    applies except on at most one affine fiber of the inner challenges. -/
theorem nonzero_row [CharP F 2] (t : Fin 16 → ℕ) (A : Mat F) (b : V F) (c : F)
    (hA : ∃ i, A i ≠ 0) :
    #{fg : V F × V F | combine t A b c fg.1 fg.2 = 0} ≤ 2 * Fintype.card F ^ 31 := by
  classical
  obtain ⟨i, hi⟩ := hA
  have inner : #{g : V F | row t A b g i = 0} ≤ Fintype.card F ^ 15 := by
    refine (Finset.card_le_card fun g hg ↦ ?_).trans (twisted_fiber (t i) hi (- b i))
    have hx : b i + ∑ j, g j ^ 2 ^ t i * A i j = 0 := (Finset.mem_filter.mp hg).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    linear_combination hx
  have bound (g : V F) : #{f : V F | combine t A b c f g = 0} ≤
      Fintype.card F ^ 15 + (if row t A b g i = 0 then Fintype.card F ^ 16 else 0) := by
    by_cases h : row t A b g i = 0
    · simp only [h, ↓reduceIte]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.le_add_left _ _
    · simp only [h, ↓reduceIte, add_zero]
      exact outer t A b g c fun he ↦ h (congrFun he i)
  rw [split_count (fun f g ↦ combine t A b c f g = 0)]
  refine (Finset.sum_le_sum fun g _ ↦ bound g).trans ?_
  rw [Finset.sum_add_distrib, scale_count (F := F), ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]
  calc _ ≤ Fintype.card F ^ 16 * Fintype.card F ^ 15 +
        Fintype.card F ^ 15 * Fintype.card F ^ 16 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ inner) _
    _ = _ := by rw [← pow_add, ← pow_add, two_mul]

/-- If both ring claims hold, a remaining false ordinary claim pays for only one fiber. -/
theorem nonzero_ordinary (t : Fin 16 → ℕ) {b : V F} (hb : b ≠ 0) (c : F) :
    #{fg : V F × V F | combine t 0 b c fg.1 fg.2 = 0} ≤ Fintype.card F ^ 31 := by
  rw [split_count (fun f g ↦ combine t 0 b c f g = 0)]
  refine (Finset.sum_le_sum fun g _ ↦ outer t 0 b g c ?_).trans_eq ?_
  · simpa [row, funext_iff] using hb
  · rw [scale_count (F := F), ← pow_add]

/-- A list with L members, at most one zero OOD defect, pays for L + 1 fibers.
    The hypotheses count only false statements on the list. -/
theorem pinned_union {ι Ω : Type*} [DecidableEq Ω] [DecidableEq ι]
    (C P : Finset ι) (bad : ι → Finset Ω) (N : ℕ) (hpin : P.card ≤ 1)
    (h : ∀ i ∈ C, (bad i).card ≤ N + if i ∈ P then N else 0) :
    (C.biUnion bad).card ≤ (C.card + 1) * N := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, Nat.add_mul, one_mul]
  have hc : (C.filter fun i ↦ i ∈ P).card ≤ 1 :=
    (Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2).trans hpin
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right N hc) _

theorem nine_bits_admit : 8 * (227 + 1) ≤ 7 * 2 ^ 9 ∧
    ¬ 8 * (227 + 1) ≤ 7 * 2 ^ 8 := by decide

namespace Deployed
open Lvm6 Lvm6.Ring Lvm Lvm.E2V LeanVM.Parameters

/-- The error matrix of a slice claim against the actual evaluation of its 64 bit planes. -/
def ringMatrix (M : ℕ) (s : SliceClaim) (q : Stack) (p b : Fin 8) : E2 :=
  frobPair univ ringW (fun i ↦ zS M s q i - s.s i) (8 * p + b)

theorem ringMatrix_nonzero (M : ℕ) (s : SliceClaim) (q : Stack) (hs : ¬ s.Holds M q) :
    ∃ p, ringMatrix M s q p ≠ 0 := by
  have hne : (fun i ↦ zS M s q i - s.s i) ≠ 0 := by
    intro h
    apply hs
    apply (sliceHolds_iff M s q).2
    exact funext fun i ↦ (sub_eq_zero.mp (congrFun h i)).symm
  obtain ⟨p, b, hb⟩ := exists_frobPair_ne hne
  exact ⟨p, fun h ↦ hb (congrFun h b)⟩

/-- This is the ring defect evaluated by the existing recursion.fast verifier, with its
    existing coordinate ordering and Frobenius exponents. -/
theorem ringMatrix_defect (M : ℕ) (s : SliceClaim) (q : Stack) (hlen : s.pt.length = M)
    (f g : Fin 8 → E2) :
    sdef M (ringOf s (List.ofFn f) (List.ofFn g)) q =
      ∑ p, f p * ∑ b, g b ^ 2 ^ (8 * p.val) * ringMatrix M s q p b := by
  rw [sdef_ringOf M s hlen f g q, ringTarget_eq]
  rw [← Finset.sum_sub_distrib]
  calc _ = ∑ i, ringW i * frobPhi 8 f g (zS M s q i - s.s i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [frobPhi_sub, mul_sub]
    _ = _ := sum_frobPhi 8 f g univ ringW _

/-- The left block uses the pointer coordinates and the right block uses the sponge coordinates. -/
def block (a d : Fin 8 → Fin 8 → E2) : Mat E2 :=
  Fin.append (fun i ↦ Fin.append (a i) (0 : Fin 8 → E2))
    (fun i ↦ Fin.append (0 : Fin 8 → E2) (d i))

def twists : Fin 16 → ℕ :=
  Fin.append (fun i : Fin 8 ↦ 8 * i.val) (fun i : Fin 8 ↦ 8 * i.val)

abbrev left {α : Type*} (v : Fin 16 → α) (i : Fin 8) := v (Fin.castAdd 8 i)
abbrev right {α : Type*} (v : Fin 16 → α) (i : Fin 8) := v (Fin.natAdd 8 i)

/-- The concrete two-block combiner equals the actual pointer and sponge defects with unit
    weights, plus the OOD constant and the remaining ordinary defects. Set unused entries of
    the ordinary vector to zero. The verifier needs no additional transcript draws. -/
theorem combine_deployed (M : ℕ) (p s : SliceClaim) (q : Stack)
    (hp : p.pt.length = M) (hs : s.pt.length = M) (v : V E2) (c : E2) (f g : V E2) :
    combine twists (block (ringMatrix M p q) (ringMatrix M s q)) v c f g =
      c + (∑ i, f i * v i) +
      sdef M (ringOf p (List.ofFn (left f)) (List.ofFn (left g))) q +
      sdef M (ringOf s (List.ofFn (right f)) (List.ofFn (right g))) q := by
  rw [ringMatrix_defect M p q hp, ringMatrix_defect M s q hs]
  simp only [combine, row, mul_add, Finset.sum_add_distrib]
  have hsplit (A B : Fin 8 → Fin 8 → E2) :
      (∑ i, f i * ∑ j, g j ^ 2 ^ twists i * block A B i j) =
        (∑ i : Fin 8, left f i * ∑ j, left g j ^ 2 ^ (8 * i.val) * A i j) +
        (∑ i : Fin 8, right f i * ∑ j, right g j ^ 2 ^ (8 * i.val) * B i j) := by
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    simp only [block, twists, Fin.append_left, Fin.append_right]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      apply congrArg (f (Fin.castAdd 8 i) * ·)
      rw [Fin.sum_univ_add (a := 8) (b := 8)]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, left]
    · apply Finset.sum_congr rfl
      intro i _
      apply congrArg (f (Fin.natAdd 8 i) * ·)
      rw [Fin.sum_univ_add (a := 8) (b := 8)]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, right]
  rw [hsplit]
  abel

theorem block_nonzero_left {a d : Fin 8 → Fin 8 → E2} (ha : ∃ i, a i ≠ 0) :
    ∃ i, block a d i ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  refine ⟨Fin.castAdd 8 i, fun h ↦ hj ?_⟩
  simpa only [block, Fin.append_left, Pi.zero_apply] using congrFun h (Fin.castAdd 8 j)

theorem block_nonzero_right {a d : Fin 8 → Fin 8 → E2} (hd : ∃ i, d i ≠ 0) :
    ∃ i, block a d i ≠ 0 := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  refine ⟨Fin.natAdd 8 i, fun h ↦ hj ?_⟩
  simpa only [block, Fin.append_right, Pi.zero_apply] using congrFun h (Fin.natAdd 8 j)

noncomputable def terminalClaim (p s : SliceClaim) (c : StackClaim6) (ordinary : Fin 16 → StackClaim6)
    (f g : V E2) : StackClaim6 :=
  c + ∑ i, f i • ordinary i +
    ringOf p (List.ofFn (left f)) (List.ofFn (left g)) +
    ringOf s (List.ofFn (right f)) (List.ofFn (right g))

private noncomputable def defectHom (M : ℕ) (q : Stack) : StackClaim6 →+ E2 where
  toFun c := sdef M c q
  map_zero' := by simp [sdef]
  map_add' a b := by
    simp only [sdef, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel

private theorem defect_smul (M : ℕ) (q : Stack) (a : E2) (c : StackClaim6) :
    defectHom M q (a • c) = a * sdef M c q := by
  simp only [defectHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sdef, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_sub]

/-- Correctness of the explicit claim-valued combiner at the field and ring maps of the entry. -/
theorem terminalClaim_defect (M : ℕ) (p s : SliceClaim) (hp : p.pt.length = M)
    (hs : s.pt.length = M) (c : StackClaim6) (ordinary : Fin 16 → StackClaim6) (q : Stack)
    (f g : V E2) :
    sdef M (terminalClaim p s c ordinary f g) q =
      combine twists (block (ringMatrix M p q) (ringMatrix M s q)) (fun i ↦ sdef M (ordinary i) q)
        (sdef M c q) f g := by
  rw [combine_deployed M p s q hp hs]
  change defectHom M q (terminalClaim p s c ordinary f g) = _
  simp only [terminalClaim, map_add, map_sum, defect_smul]
  rfl

private noncomputable def mleResidual (M : ℕ) (x : Fin M → E2) : StackClaim6 →+ E2 where
  toFun c := c.1 (List.ofFn x) - ∑ u : Fin M → Bool, c.1 (List.ofFn (bitV u)) * eqP (bitV u) x
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel

private theorem residual_smul (M : ℕ) (x : Fin M → E2) (v : E2) (a : StackClaim6) :
    mleResidual M x (v • a) = v * mleResidual M x a := by
  simp only [mleResidual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.smul_fst, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_sub]

theorem terminalClaim_mle (M : ℕ) (p s : SliceClaim) (hp : p.pt.length = M)
    (hs : s.pt.length = M) (c : StackClaim6) (ordinary : Fin 16 → StackClaim6)
    (hc : Claim.Mle M c) (ho : ∀ i, Claim.Mle M (ordinary i)) (f g : V E2) :
    Claim.Mle M (terminalClaim p s c ordinary f g) := by
  intro x
  apply sub_eq_zero.mp
  change mleResidual M x (terminalClaim p s c ordinary f g) = 0
  have hz (a : StackClaim6) (ha : Claim.Mle M a) : mleResidual M x a = 0 := sub_eq_zero.mpr (ha x)
  simp only [terminalClaim, map_add, map_sum, residual_smul, hz _ hc, hz _ (ho _),
    hz _ (ringOf_mle M p hp _ _), hz _ (ringOf_mle M s hs _ _), mul_zero,
    Finset.sum_const_zero, add_zero]

open Classical in
/-- Soundness of the concrete claim. A false constant costs one fiber, and a stack whose OOD
    claim holds can cost two. The high-dimensional set is counted symbolically. -/
theorem terminalClaim_bad (M : ℕ) (p s : SliceClaim) (hp : p.pt.length = M)
    (hs : s.pt.length = M) (c : StackClaim6) (ordinary : Fin 16 → StackClaim6) (q : Stack)
    (hbad : ¬ (c.Holds M q ∧ (∀ i, (ordinary i).Holds M q) ∧ p.Holds M q ∧ s.Holds M q)) :
    #{fg : V E2 × V E2 | (terminalClaim p s c ordinary fg.1 fg.2).Holds M q} ≤
      (2 ^ 128) ^ 31 + if c.Holds M q then (2 ^ 128) ^ 31 else 0 := by
  classical
  let A := block (ringMatrix M p q) (ringMatrix M s q)
  let b := fun i ↦ sdef M (ordinary i) q
  have heq : (univ.filter fun fg : V E2 × V E2 ↦ (terminalClaim p s c ordinary fg.1 fg.2).Holds M q) =
      univ.filter (fun fg : V E2 × V E2 ↦ combine twists A b (sdef M c q) fg.1 fg.2 = 0) :=
    Finset.filter_congr fun fg _ ↦ by rw [holds_iff_sdef, terminalClaim_defect M p s hp hs]
  rw [heq, ← card_E2]
  by_cases hc : c.Holds M q
  · simp only [hc, ↓reduceIte, ← two_mul]
    by_cases hA : ∃ i, A i ≠ 0
    · exact nonzero_row twists A b _ hA
    · have ha : A = 0 := funext fun i ↦ by simpa using not_exists.mp hA i
      have hpH : p.Holds M q := by
        by_contra h
        exact hA (block_nonzero_left (ringMatrix_nonzero M p q h))
      have hsH : s.Holds M q := by
        by_contra h
        exact hA (block_nonzero_right (ringMatrix_nonzero M s q h))
      have hb : b ≠ 0 := by
        intro h
        exact hbad ⟨hc, fun i ↦ (holds_iff_sdef M (ordinary i) q).2 (congrFun h i), hpH, hsH⟩
      rw [ha]
      exact (nonzero_ordinary twists hb _).trans (by omega)
  · simp only [hc, ↓reduceIte, add_zero]
    exact nonzero_constant twists A b (fun h ↦ hc ((holds_iff_sdef M c q).2 h))

open Classical in
/-- A list of false stacks with the OOD subsingleton pin gives a charge of at most L + 1.
    Together with the transcript group's independent grind bits, L ≤ 227 admits nine bits. -/
theorem terminalClaim_list {ι : Type*} [DecidableEq ι] (C : Finset ι) (stack : ι → Stack)
    (M : ℕ) (p s : SliceClaim) (hp : p.pt.length = M) (hs : s.pt.length = M)
    (c : StackClaim6) (ordinary : Fin 16 → StackClaim6)
    (hpin : (C.filter fun i ↦ c.Holds M (stack i)).card ≤ 1)
    (hbad : ∀ i ∈ C, ¬ (c.Holds M (stack i) ∧ (∀ j, (ordinary j).Holds M (stack i)) ∧
      p.Holds M (stack i) ∧ s.Holds M (stack i))) :
    (C.biUnion fun i ↦ univ.filter fun fg : V E2 × V E2 ↦
      (terminalClaim p s c ordinary fg.1 fg.2).Holds M (stack i)).card ≤
      (C.card + 1) * (2 ^ 128) ^ 31 := by
  apply pinned_union C (C.filter fun i ↦ c.Holds M (stack i)) _ _ hpin
  intro i hi
  simpa [hi] using terminalClaim_bad M p s hp hs c ordinary (stack i) (hbad i hi)

/-- Two maps in their original transcript order. -/
def coord (a b : List E2) (i : Fin 16) : E2 :=
  if i.val < 8 then a.getD i.val 0 else b.getD (i.val - 8) 0

theorem coord_ofFn (a b : Fin 8 → E2) (i : Fin 16) :
    coord (List.ofFn a) (List.ofFn b) i = Fin.append a b i := by
  refine Fin.addCases (m := 8) (n := 8) (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [coord, Fin.append_left, List.getD_eq_getElem?_getD, j.isLt]
    fin_cases j <;> rfl
  · rw [Fin.append_right]
    simp [coord, Fin.natAdd, List.getD_eq_getElem?_getD, j.isLt]
    fin_cases j <;> rfl

def packedFG (x : X6) : V E2 × V E2 :=
  (Fin.append x.1.1 x.2.1, Fin.append x.1.2 x.2.2)

theorem packedFG_injective : Function.Injective packedFG := by
  intro a b h
  have hf := congrArg Prod.fst h
  have hg := congrArg Prod.snd h
  apply Prod.ext <;> apply Prod.ext
  · exact funext fun i ↦ by simpa only [packedFG, Fin.append_left] using congrFun hf (Fin.castAdd 8 i)
  · exact funext fun i ↦ by simpa only [packedFG, Fin.append_left] using congrFun hg (Fin.castAdd 8 i)
  · exact funext fun i ↦ by simpa only [packedFG, Fin.append_right] using congrFun hf (Fin.natAdd 8 i)
  · exact funext fun i ↦ by simpa only [packedFG, Fin.append_right] using congrFun hg (Fin.natAdd 8 i)

noncomputable def rawClaim (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  st.headD 0 + (∑ i : Fin 16, coord o.1.1.1 o.1.2.1 i • st.getD (i.val + 1) 0) +
    ringOf p o.1.1.1 o.1.1.2 + ringOf s o.1.2.1 o.1.2.2

theorem rawClaim_out (s p : SliceClaim) (st : List StackClaim6) (y : X6 × E2) :
    rawClaim s p st (outL y) = terminalClaim p s (st.headD 0) (fun i ↦ st.getD (i.val + 1) 0)
      (packedFG y.1).1 (packedFG y.1).2 := by
  have hl (a b : Fin 8 → E2) : left (Fin.append a b) = a := funext (Fin.append_left a b)
  have hr (a b : Fin 8 → E2) : right (Fin.append a b) = b := funext (Fin.append_right a b)
  simp only [rawClaim, terminalClaim, packedFG, outL, coord_ofFn, hl, hr]

theorem rawClaim_mle (M : ℕ) (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hs : s.pt.length = M)
    (hp : p.pt.length = M) (h : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (rawClaim s p st o) := by
  intro x
  apply sub_eq_zero.mp
  change mleResidual M x (rawClaim s p st o) = 0
  have hz (a : StackClaim6) (ha : Claim.Mle M a) : mleResidual M x a = 0 := sub_eq_zero.mpr (ha x)
  have hzero : Claim.Mle M (0 : StackClaim6) := fun x ↦ by simp
  have head : Claim.Mle M (st.headD 0) := by
    cases st with
    | nil => exact hzero
    | cons x xs => exact h x List.mem_cons_self
  have elem (i : Fin 16) : Claim.Mle M (st.getD (i.val + 1) 0) := by
    by_cases hi : i.val + 1 < st.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact hzero
  simp only [rawClaim, map_add, map_sum, residual_smul, hz _ head, hz _ (elem _),
    hz _ (ringOf_mle M p hp _ _), hz _ (ringOf_mle M s hs _ _), mul_zero,
    Finset.sum_const_zero, add_zero]

open Classical in
theorem rawClaim_bad (M : ℕ) (s p : SliceClaim) (st : List StackClaim6) (hsize : st.length ≤ 17)
    (hs : s.pt.length = M) (hp : p.pt.length = M) (q : Stack)
    (hbad : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    #{y : X6 × E2 | (rawClaim s p st (outL y)).Holds M q} ≤ 2 * (2 ^ 128) ^ 32 := by
  classical
  let ordinary (i : Fin 16) := st.getD (i.val + 1) (0 : StackClaim6)
  let P (fg : V E2 × V E2) := (terminalClaim p s (st.headD 0) ordinary fg.1 fg.2).Holds M q
  have hfalse : ¬ ((st.headD 0).Holds M q ∧ (∀ j, (ordinary j).Holds M q) ∧
      p.Holds M q ∧ s.Holds M q) := by
    intro ⟨hc, ho, hp, hs⟩
    apply hbad
    refine ⟨⟨hs, hp⟩, fun c hm ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    cases i with
    | zero =>
      cases st with
      | nil => simp at hi
      | cons _ _ => exact hc
    | succ i =>
      have h := ho ⟨i, by omega⟩
      simpa only [ordinary, List.getD_eq_getElem _ _ hi] using h
  have hcard : (univ.filter P).card ≤ 2 * (2 ^ 128) ^ 31 := by
    refine (terminalClaim_bad M p s hp hs _ ordinary q hfalse).trans ?_
    split_ifs <;> omega
  have inj : (univ.filter (fun x : X6 ↦ P (packedFG x))).card ≤ (univ.filter P).card :=
    Finset.card_le_card_of_injOn packedFG (fun _ hm ↦ by simpa using hm) packedFG_injective.injOn
  have heq : (univ.filter fun y : X6 × E2 ↦ (rawClaim s p st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ P (packedFG y.1) :=
    Finset.filter_congr fun y _ ↦ by rw [rawClaim_out]
  rw [heq, card_filter_fst (γ := E2) (fun x : X6 ↦ P (packedFG x)), card_E2]
  calc _ ≤ (2 * (2 ^ 128) ^ 31) * 2 ^ 128 := Nat.mul_le_mul_right _ (inj.trans hcard)
    _ = _ := by rw [mul_assoc]; rfl

end Deployed

end TerminalClaimCombiner
