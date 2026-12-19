-- New for L13 (B_OOD2, `fs6::params::B_OOD2`): a WHIR level's interface with two independent OOD points.
-- The counts behind the two rows B_OOD2 changes, for any level interface `TailIface` (`Lvm6WhirLevel`): the pair
-- OOD group (two distinct list members agree at two independent points at most `C(L', 2)·(δ |F|^ko)²` times out of
-- `|F|^(2(ko+1))`), and the query message after two OOD claims (the glued claim has degree `t + 2` in `λ`, so the
-- bad `λ` are `(t + 2)·L'` per positions, not `(t + 1)·L'`). The second point's claim is the prover's `λ²·y'`, the
-- queries `λ³·Σ_q λ^q·(…)` (refv `whir::verify` under B_OOD2).
import Lvm6WhirLevel

/-!
# Two OOD points per level (B_OOD2)

* `OodOK2 L z z' g A'`: members of the next list with distinct messages differ at `z` or at `z'`.
  **`card_ood2Bad_le`**: the bad pairs `(z, z')` are at most `C(L', 2)·(δ·|F|^ko)²`; **`card_ood2BadG_le`**: the
  same for the group's `2(ko + 1)` values drawn as one list (`z` the first `ko + 1`, `z'` the rest).
* `glued2`, `gluedC2`: the next level's weight and claim with the two OOD claims at `λ`, `λ²` and the `k`-th
  consistency claim at `λ^(k+3)`; `coefQ2`, **`glued2_sub`**: the discrepancy is a polynomial of degree `t + 2`
  in `λ`.
* `QBad2`, **`card_qryBad2_le`**: the query message's bad values (positions' challenges, `λ`) are at most
  `|F|^(kq+1)·(t + 2)·L' + |F|·|F|^(kq+1)·((A − 1)/n)^t`.
* Controls: `oodOK2_same` (the same point twice separates exactly as one point: the pair bound needs the second
  point to be drawn independently), `coefQ2_last` (the `λ^(t+2)` coefficient is the last query's discrepancy).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-! ## The pair OOD group -/

/-- **Two-point OOD separation**: members of the next list with distinct messages differ at `z` or at `z'`. -/
def OodOK2 (z z' : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', ∀ V ∈ tupleList L.dom' g A' L.d', L.key U ≠ L.key V →
    L.ood z U ≠ L.ood z V ∨ L.ood z' U ≠ L.ood z' V

open Classical in
/-- **The pair OOD group's bad pairs**: at most `C(L', 2)·(δ·|F|^ko)²`: a bad pair `(z, z')` has two list members with
distinct messages and equal values at both, and per such pair of members the `z` and the `z'` are each among the
`δ·|F|^ko` points where the two agree (`ood_sep`), independently. -/
theorem card_ood2Bad_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  set Ls := tupleList L.dom' g A' L.d'
  let agreeAt : Tup F m' → Tup F m' → Finset (Fin (L.ko + 1) → F) := fun U V ↦
    univ.filter fun z ↦ L.ood z U = L.ood z V
  let bad : Finset (Tup F m') → Finset ((Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F)) := fun s ↦
    univ.filter fun zz ↦ ∃ U ∈ s, ∃ V ∈ s, L.key U ≠ L.key V ∧ L.ood zz.1 U = L.ood zz.1 V ∧
      L.ood zz.2 U = L.ood zz.2 V
  have hsub : (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A') ⊆
      (Ls.powersetCard 2).biUnion bad := by
    intro zz hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodOK2, not_forall, not_or, not_not,
      exists_prop] at hz
    obtain ⟨U, hU, V, hV, hk, he, he'⟩ := hz
    have hne : U ≠ V := fun h ↦ hk (h ▸ rfl)
    refine Finset.mem_biUnion.mpr ⟨{U, V}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hU (Finset.singleton_subset_iff.mpr hV), Finset.card_pair hne⟩, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨U, by simp, V, by simp, hk, he, he'⟩
  have hbad : ∀ s ∈ Ls.powersetCard 2, (bad s).card ≤ (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
    intro s hs
    obtain ⟨hsL, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨U, V, hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hU := (mem_tupleList _ _ _ _ U).mp (hsL (by simp))
    have hV := (mem_tupleList _ _ _ _ V).mp (hsL (by simp))
    by_cases hk : L.key U = L.key V
    · refine (Finset.card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
      refine Finset.filter_eq_empty_iff.mpr fun z _ ⟨a, ha, b, hb, hab, _⟩ ↦ hab ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
    · have hsep := L.ood_sep U V hU.1 hV.1 hk
      have hsub2 : bad {U, V} ⊆ agreeAt U V ×ˢ agreeAt U V := by
        intro zz hzz
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hzz
        obtain ⟨a, ha, b, hb, hab, he, he'⟩ := hzz
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        simp only [agreeAt, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨he, he'⟩
        · exact ⟨he.symm, he'.symm⟩
        · exact absurd rfl hab
      calc (bad {U, V}).card ≤ (agreeAt U V ×ˢ agreeAt U V).card := Finset.card_le_card hsub2
        _ = (agreeAt U V).card * (agreeAt U V).card := Finset.card_product _ _
        _ ≤ (L.δ * Fintype.card F ^ L.ko) * (L.δ * Fintype.card F ^ L.ko) := Nat.mul_le_mul hsep hsep
        _ = _ := (sq _).symm
  calc (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card
      ≤ ((Ls.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Ls.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Ls.powersetCard 2, (L.δ * Fintype.card F ^ L.ko) ^ 2 := Finset.sum_le_sum hbad
    _ = Ls.card.choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tupleList_le_jl L.dom' g A' L.d' hgap))

/-- Control: the same point twice separates exactly as one point (`OodOK`), so `card_ood2Bad_le`'s squared bound
comes from drawing `z'` independently of `z`. -/
theorem oodOK2_same (z : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : OodOK2 L z z g A' ↔ OodOK L z g A' := by
  simp only [OodOK2, OodOK, or_self]

/-- The two points of a group of `2(ko + 1)` values: `z` the first `ko + 1`, `z'` the rest. -/
def ood2Split (u : Fin ((L.ko + 1) + (L.ko + 1)) → F) : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) :=
  (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).symm u

open Classical in
/-- **The pair OOD group drawn as one list of `2(ko + 1)` values**: at most `C(L', 2)·(δ·|F|^ko)²` bad lists. -/
theorem card_ood2BadG_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  have e : (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A') =
      (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').map
        (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).toEmbedding := by
    ext u
    simp [ood2Split]
  rw [e, Finset.card_map]
  exact card_ood2Bad_le L g A' hgap

/-! ## The glue after two OOD claims -/

/-- **The next level's weight with two OOD points**: `W ∘ φ + λ ood_z + λ² ood_z' + Σ_k λ^(k+3) ev_{x_k} ∘ φ`. -/
noncomputable def glued2 (W : Tup F 0 →ₗ[F] F) (z z' : Fin (L.ko + 1) → F) (lam : F)
    (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood z + lam ^ 2 • L.ood z' + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) • (evx L.dom (ps k) ∘ₗ L.φ)

/-- **The next level's claim with two OOD answers**: `σ + λ y + λ² y' + Σ_k λ^(k+3) c_k`. -/
def gluedC2 {t : ℕ} (σ y y' lam : F) (c : Fin t → F) : F :=
  σ + lam * y + lam ^ 2 * y' + ∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k

/-- The coefficients of the glued claim's discrepancy as a polynomial in `λ` (degree `t + 2`). -/
noncomputable def coefQ2 (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') : Fin (L.t + 3) → F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood z U - y) (Fin.cons (L.ood z' U - y')
    fun k ↦ evx L.dom (ps k) (L.φ U) - c k))

/-- **The glued claim's discrepancy is the polynomial `Σ_j coefQ2_j λ^j`.** -/
theorem glued2_sub (W : Tup F 0 →ₗ[F] F) (σ y y' lam : F) (z z' : Fin (L.ko + 1) → F)
    (ps : Fin L.t → Fin n) (c : Fin L.t → F) (U : Tup F m') :
    glued2 L W z z' lam ps U - gluedC2 σ y y' lam c =
      ∑ j : Fin (L.t + 3), coefQ2 L W σ y y' z z' ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [glued2, gluedC2, coefQ2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, zero_add, pow_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1 + 1 + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

/-- Control: the top coefficient (`λ^(t+2)`) of a level with `t ≥ 1` queries is the last query's discrepancy, so the
glue's degree is `t + 2` exactly when that discrepancy is nonzero. -/
theorem coefQ2_last (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') (k : Fin L.t) :
    coefQ2 L W σ y y' z z' ps c U k.succ.succ.succ = evx L.dom (ps k) (L.φ U) - c k := rfl

/-- The query message's bad values `(positions' challenges, λ)` after two OOD claims. -/
def QBad2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ)
    (B : Tup F 0 → Prop) (hi : List F) (z z' : Fin (L.ko + 1) → F) (v : Fin (L.kq + 1) → F)
    (lam : F) : Prop :=
  ¬ TViol L.dom' g (glued2 L W z z' lam (L.pos v)) (gluedC2 σ y y' lam (qVals L f hi (L.pos v))) A' L.d'
    (nextB L A f B hi)

open Classical in
/-- **The query message's bad values after two OOD claims**: at most
`|F|^(kq+1)·(t + 2)·L' + |F|·|F|^(kq+1)·((A − 1)/n)^t` pairs (positions' challenges, `λ`): a list member with a
nonzero discrepancy polynomial (degree `t + 2`) has at most `t + 2` roots `λ`; a member with zero discrepancy
answers both OOD points as the claims say, so (by `OodOK2`) it has the one message of such members, agreement `< A`
with the folded word, and all positions fall in its agreement set. -/
theorem card_qryBad2_le (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ y y' : F) (A A' : ℕ) (B : Tup F 0 → Prop) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (hv : TViol L.dom f W σ A L.d B) (hood : OodOK2 L z z' g A')
    (hgap : n' * L.d' < A' * A') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  set Ls := tupleList L.dom' g A' L.d'
  set co := fun (v : Fin (L.kq + 1) → F) (U : Tup F m') ↦
    coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad : (Fin (L.kq + 1) → F) → Prop := fun v ↦
    ∃ U ∈ Ls, nextB L A f B hi U ∧ co v U = 0
  have hwit : ∀ v lam, QBad2 L f g W σ y y' A A' B hi z z' v lam →
      ∃ U ∈ Ls, nextB L A f B hi U ∧ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0 := by
    intro v lam hb
    simp only [QBad2, TViol, not_forall, not_not, exists_prop] at hb
    obtain ⟨U, hU, hag, hB, he⟩ := hb
    refine ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, hB, ?_⟩
    rw [← glued2_sub, he, sub_self]
  have hlam : ∀ v, ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞) ≤
      (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    let R : Tup F m' → Finset F := fun U ↦
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0
    have hsub : (univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam) ⊆
        ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R) ∪ (if PosBad v then univ else ∅) := by
      intro lam hl
      obtain ⟨U, hU, hB, hz⟩ := hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc : co v U = 0
      · have hp : PosBad v := ⟨U, hU, hB, hc⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩, ?_⟩)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz
    have hR : ∀ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card ≤ L.t + 2 := by
      intro U hU
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U)
        (Function.ne_iff.mp (Finset.mem_filter.mp hU).2)
    have h1 : ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card ≤ (L.t + 2) * jl n' A' L.d' :=
      calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Ls.filter fun U ↦ co v U ≠ 0, (L.t + 2) := Finset.sum_le_sum hR
        _ = (Ls.filter fun U ↦ co v U ≠ 0).card * (L.t + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ jl n' A' L.d' * (L.t + 2) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _ = _ := by ring
    calc ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R ∪ (if PosBad v then univ else ∅)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card : ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  have hpos : ((univ.filter PosBad).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, nextB L A f B hi U₀ ∧ W (L.φ U₀) = σ ∧ L.ood z U₀ = y ∧ L.ood z' U₀ = y'
    · obtain ⟨U₀, hU₀, hB₀, hW₀, hy₀, hy₀'⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hU₀' := (mem_tupleList _ _ _ _ U₀).mp hU₀
      have hS : S.card ≤ A - 1 := by
        by_contra hlt
        have hA : A ≤ S.card := by omega
        refine hv _ (L.cand_deg U₀ hi hU₀'.1) hA (hB₀ hA) ?_
        simp only [map_add, hWH, add_zero, hW₀]
      have hsub : univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        obtain ⟨U, hU, _, hc⟩ := (Finset.mem_filter.mp hv').2
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have e1 := congrFun hc (Fin.succ 0)
          have e2 := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at e1 e2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (e1.trans hy₀.symm)
          · exact h (e2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have := congrFun hc k.succ.succ.succ
        simp only [co, coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, this]
        ring
      calc ((univ.filter PosBad).card : ℝ≥0∞)
          ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
        _ ≤ _ := by gcongr
    · have : univ.filter PosBad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U, hU, hB, hc⟩ ↦ h0 ⟨U, hU, hB, ?_, ?_, ?_⟩
        · simpa [co, coefQ2, sub_eq_zero] using congrFun hc 0
        · simpa [co, coefQ2, sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hc (Fin.succ (Fin.succ 0))
      rw [this]
      simp
  have hsplit : (univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (L.kq + 1) → F,
        ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞)
      ≤ ∑ v : Fin (L.kq + 1) → F, ((((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0)) := Finset.sum_le_sum fun v _ ↦ hlam v
    _ = (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          Fintype.card F * ((univ.filter PosBad).card : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm (Fintype.card F : ℝ≥0∞)]
        push_cast
        ring
    _ ≤ _ := by gcongr

end Lvm6.Whir
