import LvmNovelBasis
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import PackedBundle0059
import Mathlib.Algebra.BigOperators.Fin
import PackedBundle0046
import PackedBundle0043

section BroadPackedBundle0078
section ScopeLvm6WhirMsg
-- New for lvm6 (WP W1). The messages of the deployed code over any field `F ⊇ K` (deployed: `E2`):
-- the novel-basis message polynomial, its range and injectivity, the low part `lowMsgF` modulo the
-- subspace polynomial `W_κ`, and the out-of-domain functional (the multilinear extension of the
-- message at a point) with its separation by Schwartz–Zippel. Ported from season 1's
-- `LvmNovelBasis` (`msgPoly`, `range_msgPoly`, `msgPoly_injective`; there over season 1's `E`) and
-- leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tuple.lean` (`vanE`, `lowMsg`,
-- `msgPoly_lowMsg`, `lowMsg_msgPoly_add`) @ fdb317982, with the field a parameter.



/-!
# Messages, low parts and OOD functionals (W1)

* `novelF j`, `msgPolyF κ g = Σ_u g(u)·X_⟨u⟩` over `F`; `range_msgPolyF`: the polynomials of degree
  `< 2^κ`; `msgPolyF_injective`.
* `vanF κ` (monic, degree `2^κ`), `lowMsgF κ P`: the message of `P mod W_κ` (`F`-linear);
  `msgPolyF_lowMsgF`, `lowMsgF_msgPolyF_add`: the low part of `P_g + W_κ·H` is `g`.
* `mlePoly g`: the multilinear extension of a message on `ν` variables; `mleEval z g`; `mlePoly_ne_zero`,
  `totalDegree_mlePoly_le`; **`card_mle_eq_le`**: two distinct messages agree at at most
  `ν · |F|^(ν−1)` points.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir Polynomial Finset

variable {F : Type} [Field F] [Algebra K F]

/-! ## The message polynomial over `F` -/

/-- The novel basis polynomial over `F`. -/
noncomputable abbrev novelF (j : ℕ) : F[X] := (novel j).map (algebraMap K F)

/-- **The message polynomial** `P_g = Σ_u g(u)·X_⟨u⟩` over `F`. -/
noncomputable def msgPolyF (κ : ℕ) : ((Fin κ → Bool) → F) →ₗ[F] F[X] where
  toFun g := ∑ u, g u • novelF (bitsToNat u)
  map_add' g h := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

theorem novelF_mem_degreeLT {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) :
    novelF (F := F) (bitsToNat u) ∈ degreeLT F (2 ^ κ) := by
  have hlt : bitsToNat u < 2 ^ 64 :=
    lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [natDegree_map, natDegree_novel hlt]
  exact_mod_cast bitsToNat_lt u

theorem msgPolyF_single {κ : ℕ} (u : Fin κ → Bool) :
    msgPolyF (F := F) κ (Pi.single u 1) = novelF (bitsToNat u) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ` (for `κ ≤ 64`). -/
theorem range_msgPolyF {κ : ℕ} (hκ : κ ≤ 64) :
    LinearMap.range (msgPolyF (F := F) κ) = degreeLT F (2 ^ κ) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (novelF_mem_degreeLT hκ u)
  · suffices H : ∀ n ≤ 2 ^ κ, degreeLT F n ≤ LinearMap.range (msgPolyF (F := F) κ) from
      H _ le_rfl
    intro n
    induction n with
    | zero =>
      intro _ p hp
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
      have hp0 : p = 0 := Polynomial.ext fun m ↦ by simpa using hp m (Nat.zero_le m)
      rw [hp0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro hn p hp
      set u := (bitsEquiv κ).symm ⟨n, hn⟩ with hu_def
      have hu : bitsToNat u = n := by rw [← bitsEquiv_val, hu_def, Equiv.apply_symm_apply]
      have hn64 : n < 2 ^ 64 :=
        lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ)
      set q : F[X] := novelF n
      have hqdeg : q.natDegree = n := by rw [natDegree_map, natDegree_novel hn64]
      have hq0 : q ≠ 0 := by
        rw [Ne, Polynomial.map_eq_zero_iff (algebraMap K F).injective]
        exact novel_ne_zero n
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      set c := p.coeff n / q.leadingCoeff
      have hp' : p - c • q ∈ degreeLT F n := by
        rw [mem_degreeLT, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases eq_or_lt_of_le hm with hm | hm
        · subst hm
          rw [← hqdeg, coeff_natDegree, hqdeg, div_mul_cancel₀ _ hlc, sub_self]
        · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
          rw [hp m (by exact_mod_cast hm), coeff_eq_zero_of_natDegree_lt
            (by (clear * - hn hu hqdeg hm; omega)), mul_zero, sub_zero]
      have hq : q ∈ LinearMap.range (msgPolyF (F := F) κ) :=
        ⟨Pi.single u 1, by rw [msgPolyF_single, hu]⟩
      have := Submodule.add_mem _ (ih (by (clear * - hn hu hqdeg; omega)) hp')
        (Submodule.smul_mem _ c hq)
      rwa [sub_add_cancel] at this

/-- The message polynomial is injective (for `κ ≤ 64`), by dimension count. -/
theorem msgPolyF_injective {κ : ℕ} (hκ : κ ≤ 64) :
    Function.Injective (msgPolyF (F := F) κ) := by
  have hmem : ∀ g, msgPolyF (F := F) κ g ∈ degreeLT F (2 ^ κ) := fun g ↦
    (range_msgPolyF (F := F) hκ) ▸ LinearMap.mem_range_self _ g
  set f := (msgPolyF (F := F) κ).codRestrict (degreeLT F (2 ^ κ)) hmem
  have hrank : Module.finrank F ((Fin κ → Bool) → F) =
      Module.finrank F (degreeLT F (2 ^ κ)) := by
    rw [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv F (2 ^ κ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have : FiniteDimensional F (degreeLT F (2 ^ κ)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F (2 ^ κ)).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    rw [← range_msgPolyF hκ] at hp
    obtain ⟨g, rfl⟩ := hp
    exact ⟨g, rfl⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro a b hab
  exact hinj (Subtype.ext hab)

/-- The message polynomial has degree below `2^κ`. -/
theorem natDegree_msgPolyF_lt {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → F) :
    (msgPolyF κ g).degree < (2 ^ κ : ℕ) := by
  have : msgPolyF κ g ∈ degreeLT F (2 ^ κ) :=
    (range_msgPolyF (F := F) hκ) ▸ LinearMap.mem_range_self _ g
  rwa [mem_degreeLT] at this

/-! ## The low part -/

/-- The subspace polynomial `W_κ` over `F`. -/
noncomputable def vanF (κ : ℕ) : F[X] := (vanishing κ).map (algebraMap K F)

theorem vanF_monic (κ : ℕ) : (vanF (F := F) κ).Monic :=
  Monic.map _ (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)

theorem natDegree_vanF (κ : ℕ) : (vanF (F := F) κ).natDegree = 2 ^ κ := by
  rw [vanF, natDegree_map, natDegree_vanishing]

theorem modByMonic_mem_rangeF {κ : ℕ} (hκ : κ ≤ 64) (P : F[X]) :
    P %ₘ vanF κ ∈ LinearMap.range (msgPolyF (F := F) κ) := by
  rw [range_msgPolyF hκ, mem_degreeLT]
  have := degree_modByMonic_lt P (vanF_monic (F := F) κ)
  rwa [degree_eq_natDegree (vanF_monic κ).ne_zero, natDegree_vanF] at this

/-- **The message of the low part**, `F`-linear: `msgPolyF κ (lowMsgF κ P) = P mod W_κ`. -/
noncomputable def lowMsgF (κ : ℕ) : F[X] →ₗ[F] ((Fin κ → Bool) → F) :=
  if hκ : κ ≤ 64 then
    (LinearEquiv.ofInjective (msgPolyF κ) (msgPolyF_injective hκ)).symm.toLinearMap ∘ₗ
      (modByMonicHom (vanF κ)).codRestrict _ (modByMonic_mem_rangeF hκ)
  else 0

theorem msgPolyF_lowMsgF {κ : ℕ} (hκ : κ ≤ 64) (P : F[X]) :
    msgPolyF κ (lowMsgF κ P) = P %ₘ vanF κ := by
  simp only [lowMsgF, hκ, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply]
  rfl

/-- **The low part of `P_g + W_κ·H` is `g`.** -/
theorem lowMsgF_msgPolyF_add {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → F) (H : F[X]) :
    lowMsgF κ (msgPolyF κ g + vanF κ * H) = g := by
  apply msgPolyF_injective hκ
  rw [msgPolyF_lowMsgF hκ]
  have hlt : (msgPolyF κ g).degree < (vanF (F := F) κ).degree := by
    rw [degree_eq_natDegree (vanF_monic κ).ne_zero, natDegree_vanF]
    exact natDegree_msgPolyF_lt hκ g
  have h0 : (vanF κ * H) %ₘ vanF κ = 0 :=
    (modByMonic_eq_zero_iff_dvd (vanF_monic κ)).mpr (dvd_mul_right _ _)
  rw [← modByMonicHom_apply, map_add, modByMonicHom_apply, modByMonicHom_apply, h0, add_zero,
    (modByMonic_eq_self_iff (vanF_monic κ)).mpr hlt]

/-- The low part of `W_κ·H` is zero. -/
theorem lowMsgF_vanF_mul {κ : ℕ} (hκ : κ ≤ 64) (H : F[X]) : lowMsgF κ (vanF κ * H) = 0 := by
  have := lowMsgF_msgPolyF_add hκ (0 : (Fin κ → Bool) → F) H
  rwa [map_zero, zero_add] at this

/-! ## The OOD functional: the multilinear extension -/

/-- The multilinear extension of a message on `ν` variables. -/
noncomputable def mlePoly {ν : ℕ} (g : (Fin ν → Bool) → F) : MvPolynomial (Fin ν) F :=
  ∑ x, MvPolynomial.C (g x) *
    ∏ i, (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i)

/-- The multilinear extension at a point, linear in the message. -/
noncomputable def mleEval {ν : ℕ} (z : Fin ν → F) : ((Fin ν → Bool) → F) →ₗ[F] F where
  toFun g := MvPolynomial.eval z (mlePoly g)
  map_add' g h := by simp [mlePoly, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by simp [mlePoly, Finset.mul_sum, mul_assoc]

omit [Algebra K F] in
theorem mlePoly_sub {ν : ℕ} (g h : (Fin ν → Bool) → F) : mlePoly (g - h) = mlePoly g - mlePoly h := by
  simp [mlePoly, sub_mul, Finset.sum_sub_distrib]

omit [Algebra K F] in
/-- The extension at a cube point is the message's value. -/
theorem eval_mlePoly_bool {ν : ℕ} (g : (Fin ν → Bool) → F) (y : Fin ν → Bool) :
    MvPolynomial.eval (fun i ↦ if y i then (1 : F) else 0) (mlePoly g) = g y := by
  classical
  simp only [mlePoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  rw [Finset.sum_eq_single y]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    by_cases h : y i <;> simp [h]
  · intro x _ hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact hxy (funext fun i ↦ not_not.mp ((not_exists.mp hc) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · simp

omit [Algebra K F] in
theorem mlePoly_ne_zero {ν : ℕ} {g : (Fin ν → Bool) → F} (hg : g ≠ 0) : mlePoly g ≠ 0 := by
  intro h
  apply hg
  funext y
  rw [← eval_mlePoly_bool g y, h, map_zero, Pi.zero_apply]

omit [Algebra K F] in
theorem totalDegree_mlePoly_le {ν : ℕ} (g : (Fin ν → Bool) → F) : (mlePoly g).totalDegree ≤ ν := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i : MvPolynomial (Fin ν) F).totalDegree
      ≤ ∑ _i : Fin ν, 1 := Finset.sum_le_sum fun i _ ↦ by
        split
        · exact (MvPolynomial.totalDegree_X i).le
        · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
    _ = ν := by simp

/-- **OOD separation** (Schwartz–Zippel): two distinct messages on `ν = k + 1` variables have equal
extensions at at most `(k + 1) · |F|^k` points. -/
theorem card_mle_eq_le [Fintype F] [DecidableEq F] {k : ℕ} {g h : (Fin (k + 1) → Bool) → F} (hgh : g ≠ h) :
    (univ.filter fun z : Fin (k + 1) → F ↦ mleEval z g = mleEval z h).card ≤
      (k + 1) * Fintype.card F ^ k := by
  have hp : mlePoly (g - h) ≠ 0 := mlePoly_ne_zero (sub_ne_zero.mpr hgh)
  have hz := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at hz
  have hF : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hF] at hz
  have hset : (univ.filter fun z : Fin (k + 1) → F ↦ mleEval z g = mleEval z h) =
      univ.filter fun z ↦ MvPolynomial.eval z (mlePoly (g - h)) = 0 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [mleEval, mlePoly_sub, sub_eq_zero]
  rw [hset]
  have h1 : ((univ.filter fun z : Fin (k + 1) → F ↦
      MvPolynomial.eval z (mlePoly (g - h)) = 0).card : ℚ≥0) * Fintype.card F ≤
      ((k + 1) * Fintype.card F ^ k : ℕ) * Fintype.card F := by
    calc _ ≤ ((mlePoly (g - h)).totalDegree : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ (k + 1) := hz
      _ ≤ ((k + 1 : ℕ) : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ (k + 1) := by
          gcongr; exact_mod_cast totalDegree_mlePoly_le _
      _ = _ := by push_cast; ring
  exact_mod_cast le_of_mul_le_mul_right h1 hF

end Lvm6.Whir

end ScopeLvm6WhirMsg

section ScopeSubfield32Basis


set_option autoImplicit false
namespace Lvm6.Subfield32
open LeanVM.Parameters

/-- Add the indicated source bit into a set of target bits. The target mask omits the source, so the same operation reverses it. -/
structure Shear where
  bit : Nat
  targets : Nat
  deriving DecidableEq, Repr

namespace Shear

def Good (s : Shear) : Prop := s.targets < 2^64 ∧ s.targets.testBit s.bit = false
instance (s : Shear) : Decidable s.Good := inferInstanceAs (Decidable (_ ∧ _))

def run (s : Shear) (a : Nat) : Nat := if a.testBit s.bit then a ^^^ s.targets else a

theorem invol (s : Shear) (hg : s.Good) (a : Nat) : s.run (s.run a) = a := by
  unfold run
  cases h : a.testBit s.bit <;> simp [h, Nat.testBit_xor, hg.2, Nat.xor_assoc]

theorem additive (s : Shear) (a b : Nat) : s.run (a ^^^ b) = s.run a ^^^ s.run b := by
  unfold run
  cases h : a.testBit s.bit <;> cases k : b.testBit s.bit <;> simp [h,k,Nat.testBit_xor]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases s.targets.testBit i <;> decide

theorem bounded (s : Shear) (hg : s.Good) {a : Nat} (ha : a < 2^64) : s.run a < 2^64 := by
  unfold run
  split
  · exact Nat.xor_lt_two_pow ha hg.1
  · exact ha

end Shear

def change : List Shear → Nat → Nat
  | [], a => a
  | s::ss, a => change ss (s.run a)

theorem change_inj {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) : Function.Injective (change ss) := by
  induction ss with
  | nil => exact fun _ _ eq => eq
  | cons s ss ih =>
    intro a b h
    have hs := hg s (by simp)
    have h' : s.run a = s.run b := ih (fun v hv => hg v (by simp [hv])) h
    simpa [s.invol hs] using congrArg s.run h'

theorem change_xor (ss : List Shear) (a b : Nat) : change ss (a ^^^ b) = change ss a ^^^ change ss b := by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih => simp only [change, Shear.additive, ih]

theorem change_bounded {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) {a : Nat} (ha : a < 2^64) :
    change ss a < 2^64 := by
  induction ss generalizing a with
  | nil => exact ha
  | cons s ss ih =>
    exact ih (fun v hv => hg v (by simp [hv])) (s.bounded (hg s (by simp)) ha)

end Lvm6.Subfield32

end ScopeSubfield32Basis

section ScopeSubfield32Domain


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

namespace Lvm6.Subfield32
open LeanVM.Parameters

/-- A circuit for the 64 input basis vectors. The first 32 are the powers of
the norm of the polynomial generator and the second 32 their multiples by that generator. -/
def gates : List Shear := [
  ⟨63,0x12af9beef67bc658⟩, ⟨62,0x3b3de32c87c7d66b⟩, ⟨62,0x8000000000000000⟩,
  ⟨63,0x4000000000000000⟩, ⟨62,0x8000000000000000⟩, ⟨61,0x049bdf9582e01b65⟩,
  ⟨61,0x8000000000000000⟩, ⟨63,0x2000000000000000⟩, ⟨61,0x8000000000000000⟩,
  ⟨60,0x6656cfdeaf9196fc⟩, ⟨59,0xa670d41b1fb2478e⟩, ⟨59,0x1000000000000000⟩,
  ⟨60,0x0800000000000000⟩, ⟨59,0x1000000000000000⟩, ⟨58,0x708dc55ba0507ea2⟩,
  ⟨57,0x4093e687ae4d84d9⟩, ⟨57,0x1000000000000000⟩, ⟨60,0x0200000000000000⟩,
  ⟨57,0x1000000000000000⟩, ⟨56,0xf0dbba3bfd2e0782⟩, ⟨55,0x7004ec53905692b8⟩,
  ⟨54,0xc017202fabd95165⟩, ⟨54,0x0200000000000000⟩, ⟨57,0x0040000000000000⟩,
  ⟨54,0x0200000000000000⟩, ⟨53,0x1e1fde10318d7d43⟩, ⟨53,0x0080000000000000⟩,
  ⟨55,0x0020000000000000⟩, ⟨53,0x0080000000000000⟩, ⟨52,0xddcab3d824d03b03⟩,
  ⟨52,0x0020000000000000⟩, ⟨53,0x0010000000000000⟩, ⟨52,0x0020000000000000⟩,
  ⟨51,0xda06ac76e718df3f⟩, ⟨51,0x0100000000000000⟩, ⟨56,0x0008000000000000⟩,
  ⟨51,0x0100000000000000⟩, ⟨50,0x6730924f4e0342d3⟩, ⟨49,0x1111f5427a4e988e⟩,
  ⟨48,0x643af8ef942ff51e⟩, ⟨47,0x5b71142b057933f5⟩, ⟨46,0x336d38b9b2e15b51⟩,
  ⟨46,0x0000800000000000⟩, ⟨47,0x0000400000000000⟩, ⟨46,0x0000800000000000⟩,
  ⟨45,0x428c83552bbdd0f4⟩, ⟨45,0x0000400000000000⟩, ⟨46,0x0000200000000000⟩,
  ⟨45,0x0000400000000000⟩, ⟨44,0x84d1490a3ab75ed7⟩, ⟨43,0xeb31479b0152cbea⟩,
  ⟨42,0x4660f1a955f74db8⟩, ⟨42,0x0000080000000000⟩, ⟨43,0x0000040000000000⟩,
  ⟨42,0x0000080000000000⟩, ⟨41,0x2120b9e6759acd7c⟩, ⟨41,0x0000040000000000⟩,
  ⟨42,0x0000020000000000⟩, ⟨41,0x0000040000000000⟩, ⟨40,0xa0bc90378f63c51a⟩,
  ⟨39,0xe463a869f91f4107⟩, ⟨38,0x167c4c217f7f3073⟩, ⟨37,0xff47a1161defe440⟩,
  ⟨37,0x0000004000000000⟩, ⟨38,0x0000002000000000⟩, ⟨37,0x0000004000000000⟩,
  ⟨36,0x21143ae2608d1ab7⟩, ⟨35,0xb7b0ef567f3a6778⟩, ⟨34,0x196721220460cfef⟩,
  ⟨33,0x25f8b141b3faa2ef⟩, ⟨33,0x0000002000000000⟩, ⟨37,0x0000000200000000⟩,
  ⟨33,0x0000002000000000⟩, ⟨32,0xf806cc64209b7f72⟩, ⟨32,0x0000000200000000⟩,
  ⟨33,0x0000000100000000⟩, ⟨32,0x0000000200000000⟩, ⟨31,0xeb55548e2eb8fd33⟩,
  ⟨30,0x5fcdda7a1b3e30f8⟩, ⟨30,0x0000000100000000⟩, ⟨32,0x0000000040000000⟩,
  ⟨30,0x0000000100000000⟩, ⟨29,0xf35117b55ed28961⟩, ⟨28,0x1226616ccc8ba7ee⟩,
  ⟨28,0x0000000020000000⟩, ⟨29,0x0000000010000000⟩, ⟨28,0x0000000020000000⟩,
  ⟨27,0x47db9f5542597c6c⟩, ⟨27,0x0000000020000000⟩, ⟨29,0x0000000008000000⟩,
  ⟨27,0x0000000020000000⟩, ⟨26,0x1aef05231192fcf4⟩, ⟨25,0x0028abb751b2cf71⟩,
  ⟨25,0x0000000004000000⟩, ⟨26,0x0000000002000000⟩, ⟨25,0x0000000004000000⟩,
  ⟨24,0xfc6959c70009a196⟩, ⟨24,0x0000000004000000⟩, ⟨26,0x0000000001000000⟩,
  ⟨24,0x0000000004000000⟩, ⟨23,0xad3bc36ba6541dba⟩, ⟨23,0x0000000001000000⟩,
  ⟨24,0x0000000000800000⟩, ⟨23,0x0000000001000000⟩, ⟨22,0xeedc4d468333ade7⟩,
  ⟨22,0x0000000000800000⟩, ⟨23,0x0000000000400000⟩, ⟨22,0x0000000000800000⟩,
  ⟨21,0xe9e48c215fcf8371⟩, ⟨20,0x4ad8070886ec2dfb⟩, ⟨19,0x519f464174425f9b⟩,
  ⟨18,0xe3f01d136cf2f06f⟩, ⟨18,0x0000000000080000⟩, ⟨19,0x0000000000040000⟩,
  ⟨18,0x0000000000080000⟩, ⟨17,0x51802c30ff08e5c7⟩, ⟨17,0x0000000000040000⟩,
  ⟨18,0x0000000000020000⟩, ⟨17,0x0000000000040000⟩, ⟨16,0x1eb7ab909350613d⟩,
  ⟨15,0x4a2a61a3ad187e01⟩, ⟨15,0x0000000000020000⟩, ⟨17,0x0000000000008000⟩,
  ⟨15,0x0000000000020000⟩, ⟨14,0xbc155d0fa48cade1⟩, ⟨13,0x0d688647bf95d315⟩,
  ⟨12,0x04e2febc91f3e2b5⟩, ⟨11,0xa54b5ecb964e0438⟩, ⟨10,0x1d2db6f747a040ba⟩,
  ⟨10,0x0000000000002000⟩, ⟨13,0x0000000000000400⟩, ⟨10,0x0000000000002000⟩,
  ⟨9,0x0d5462c39713b04c⟩, ⟨9,0x0000000000000800⟩, ⟨11,0x0000000000000200⟩,
  ⟨9,0x0000000000000800⟩, ⟨8,0xa540d14a0b64661e⟩, ⟨7,0xee00e1bba9601633⟩,
  ⟨6,0xad24c1983a866400⟩, ⟨6,0x0000000000000200⟩, ⟨9,0x0000000000000040⟩,
  ⟨6,0x0000000000000200⟩, ⟨5,0x55861414a2165416⟩, ⟨5,0x0000000000000100⟩,
  ⟨8,0x0000000000000020⟩, ⟨5,0x0000000000000100⟩, ⟨4,0x58ac9a23d208ac41⟩,
  ⟨3,0x5c79d7311f0ac940⟩, ⟨3,0x0000000000000010⟩, ⟨4,0x0000000000000008⟩,
  ⟨3,0x0000000000000010⟩, ⟨2,0x5d57376e5f9a7d02⟩, ⟨2,0x0000000000000008⟩,
  ⟨3,0x0000000000000004⟩, ⟨2,0x0000000000000008⟩, ⟨1,0xb8c446ceee050a08⟩
]

theorem gates_good : ∀ s ∈ gates, s.Good := by
  have hs : gates.all (fun s => decide s.Good) = true := by decide
  intro s h
  exact of_decide_eq_true (List.all_eq_true.mp hs s h)

def encode (v : Nat) : Nat := change gates v
def point (v : Nat) : K := K.ofBits (encode v)

theorem encode_injective : Function.Injective encode := change_inj gates_good

theorem encode_bounded {a : Nat} (h : a < 2^64) : encode a < 2^64 := change_bounded gates_good h

theorem point_injOn : Set.InjOn point (Set.Iio (2^64)) := by
  intro a ha b hb h
  apply encode_injective
  exact LeanVM.Protocol.Whir.ofBits_injOn (encode_bounded ha) (encode_bounded hb) h

theorem point_xor (a b : Nat) : point (a ^^^ b) = point a + point b := by
  rw [point, encode, change_xor, LeanVM.Protocol.Whir.ofBits_xor]
  rfl

@[simp] theorem point_zero : point 0 = 0 := by decide
@[simp] theorem point_one : point 1 = 1 := by decide

/-- Concrete images of the coordinate vectors, matching the independent producer and its wire codec. -/
def coordinates : Array Nat := #[
  0x0000000000000001, 0xb8c446ceee050a0a, 0xe59371a0b19f7702, 0x5c79d7311f0ac950,
  0x58ac9a23d208ac45, 0x507db9592f84844d, 0xad24c1983a866600, 0x5e15840fbae936c3,
  0xfcc2ab3699fc7c7d, 0x199a05ca03006052, 0xaf54807df1cabd91, 0x5eb72afd85025c89,
  0xae2f2da36409dd9a, 0xfb20ee9b22f7def3, 0xe9584eecc4a45719, 0x1e04433d5888d53b,
  0x4136253abfe763cc, 0xa00c96c8f614b0f7, 0x1dd8ddac15ac67a8, 0x405b386955231e9e,
  0xfe07faf285508130, 0x0bf4d53553e22d10, 0xec0bb6c37bfb4031, 0xb398486973503bc7,
  0xbf0c6b463a3ced69, 0x1f51dad88c98fb65, 0x05b339124a4e88f3, 0x42ecedebb5f2ae41,
  0x4acae9d1a60e1a70, 0xa125d8e2afb19a15, 0x0d5c41f1e166752e, 0x0b297761883bf096,
  0x0000000000000002, 0x71888d9ddc0a140f, 0xcb26e341633eee1f, 0xb8f3ae623e1592a0,
  0xb1593447a411588a, 0xa0fb72b25f09089a, 0x5a498330750ccc1b, 0xbc2b081f75d26d86,
  0xf985566d33f8f8e1, 0x33340b940600c0a4, 0x5ea900fbe3957b39, 0xbd6e55fb0a04b912,
  0x5c5e5b46c813bb2f, 0xf641dd3645efbdfd, 0xd2b09dd98948ae29, 0x3c08867ab111aa76,
  0x826c4a757fcec798, 0x40192d91ec2961f5, 0x3bb1bb582b58cf50, 0x80b670d2aa463d3c,
  0xfc0ff5e50aa1027b, 0x17e9aa6aa7c45a20, 0xd8176d86f7f68079, 0x673090d2e6a07795,
  0x7e18d68c7479dac9, 0x3ea3b5b11931f6ca, 0x0b667224949d11e6, 0x85d9dbd76be55c82,
  0x9595d3a34c1c34e0, 0x424bb1c55f633431, 0x1ab883e3c2ccea5c, 0x1652eec31077e12c
]

theorem coordinates_exact : ∀ i : Fin 64, encode (2^i.val) = coordinates[i.val]! := by decide

end Lvm6.Subfield32

end ScopeSubfield32Domain

section ScopeLvmCompileCodec
-- WP-5 (FS). New for lvm (BLUEPRINT §2.2): the byte decoders of the compiled verifier and the
-- uniformity of challenges.



/-!
# Byte decoders and uniform challenges

* `kOfBytes b`: the first 8 bytes of `b`, little-endian, as the bit pattern of a `K` word.
* `eOfBytes b`: the first 24 bytes as three `K` limbs (limb `j` = bytes `8j … 8j+7`).
* `chalOf a`: the challenge of an answer, lanes 0–2 of the digest as an `E` element (BLUEPRINT
  §2.2).
* **`chalOf_sum`**: every challenge has exactly `2^64` answers (the last 8 bytes are free), so the
  average over uniform digests of a function of the challenge is its average over `E`.
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

/-- 8 bytes, little-endian, as a `K` word. -/
def kOfBytes (b : Bytes) : K :=
  BF64.ofBitVec (BitVec.ofFin (Fin.cast (by norm_num [UInt8.size])
    (finFunctionFinEquiv (fun i : Fin 8 => (b.getD i 0).toFin))))

/-- 24 bytes as an `E` scalar, limb `j` from bytes `8j … 8j+7`. -/
def eOfBytes (b : Bytes) : E :=
  (CompPoly.Extension.Ext.equivFn BF64.ext3Params).symm fun j => kOfBytes (b.drop (8 * j.val))

/-- The challenge of an answer: lanes 0–2 as an `E` element. -/
def chalOf (a : Digest) : E := eOfBytes a.toList

/-- Equal words from `kOfBytes` have equal first eight bytes. -/
theorem getD_of_kOfBytes_eq {b b' : Bytes} (h : kOfBytes b = kOfBytes b') (i : Fin 8) :
    b.getD i 0 = b'.getD i 0 := by
  unfold kOfBytes at h
  have h1 := congrArg BF64.toBitVec h
  simp only [BF64.toBitVec_ofBitVec] at h1
  simp only [BitVec.ofFin.injEq, Fin.cast_inj, EmbeddingLike.apply_eq_iff_eq] at h1
  exact UInt8.toFin_inj.mp (congrFun h1 i)

/-- Byte `i` after the first `m` bytes of a digest. -/
theorem getD_drop_toList (a : Digest) (m i : ℕ) (h : m + i < 32) :
    (a.toList.drop m).getD i 0 = a[m + i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The challenge and the last eight bytes determine the digest. -/
theorem chalOf_injective : Function.Injective fun a : Digest =>
    (chalOf a, fun i : Fin 8 => (a[24 + (i : ℕ)]'(by omega)).toFin) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  have h3 := (CompPoly.Extension.Ext.equivFn BF64.ext3Params).symm.injective h1
  apply Vector.ext
  intro k hk
  by_cases hk24 : k < 24
  · have hj := congrFun h3 ⟨k / 8, by simp; omega⟩
    have := getD_of_kOfBytes_eq hj ⟨k % 8, by omega⟩
    simp only at this
    rw [getD_drop_toList _ _ _ (by omega), getD_drop_toList _ _ _ (by omega)] at this
    simpa [Nat.div_add_mod] using this
  · have := congrFun h2 ⟨k - 24, by omega⟩
    simp only at this
    have := UInt8.toFin_inj.mp this
    simpa [show 24 + (k - 24) = k by omega] using this

/-- **Uniform answers give uniform challenges.** -/
theorem chalOf_sum (f : E → ℝ≥0) : ∑ a : Digest, f (chalOf a) = 2 ^ 64 * ∑ c : E, f c := by
  have hbij : Function.Bijective fun a : Digest =>
      (chalOf a, fun i : Fin 8 => (a[24 + (i : ℕ)]'(by omega)).toFin) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨chalOf_injective, ?_⟩
    simp [Fintype.card_prod, BF64.card_ext3, UInt8.size]
  rw [Fintype.sum_bijective _ hbij (fun a => f (chalOf a)) (fun p => f p.1) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  norm_num

end Lvm.FS

end ScopeLvmCompileCodec

section ScopeFullMerkleLog
-- WP-5 (FS). New for lvm (BLUEPRINT §7.3, A8). After FR's `FRLog` (`FullBad`, `full_bad_step_le`), with
-- every 32-byte window of every query as the referenced digests.


/-!
# The bad events of a log

A digest a query *references* is any of its 32-byte windows (`InWins`), for a query of at most
`queryCap` bytes (no verifier asks a longer one). This covers, at once, a Fiat–Shamir state (the
window at offset `0`), a cap node absorbed in a message (BLUEPRINT A8), and the two children of a
Merkle node query.

* **`FullBad L`**: a repeated query, a collision (two entries, one answer), or a **window hit**: an
  answer equal to a window of a query asked before it or by the same entry.
* **`full_bad_step_le`**: on a log with no bad event, at most `|L| + (|L| + 1)·2^20` of the `2^256`
  answers to a fresh query make it bad; **`full_bad_step_frac`**: at most `fullBadCount = 2^96 + 2^116`
  below `logCap` (a per-query charge of `fullBadCount / 2^256 < 2^-139`).
* `not_fullBad_of_append`: a prefix of a log without bad events has none.
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

/-- Structured reference offsets of a query of length `n` (`K_ref = 18 = kRef4Ary`, identical to `refOffsets4Ary`):
* `0, 32, ..., 512`: Fiat–Shamir previous state `st`, 4-ary node children, 16-root cap chunks, and `lv = 0` caps at `32*k`;
* `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce + `.sample` (`commitPartB`). -/
def refOffsets (n : ℕ) : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, n - 40]

theorem mem_refOffsets_zero (n : ℕ) : 0 ∈ refOffsets n := by simp [refOffsets]

theorem mem_refOffsets_32 (n : ℕ) : 32 ∈ refOffsets n := by simp [refOffsets]

/-- `v` is one of the structured 32-byte reference windows (`refOffsets q.size`, `K_ref = 7`) of
the query `q`, of at most `queryCap` bytes. -/
def InWins (v : Digest) (q : ByteArray) : Prop :=
  q.size ≤ queryCap ∧ ∃ k ∈ refOffsets q.size, k + 32 ≤ q.size ∧ v = win q k

/-- *Window hit*: an answer equal to a window of a query asked before it or by the same entry. -/
def WinHit (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length), InWins L[j].2 (L[i]'(by omega)).1

/-- **The bad events of a log**: a repeated query, a collision, a window hit. -/
def FullBad (L : Log) : Prop := ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup ∨ WinHit L

/-- The bad-answer count below `logCap`: `|L| + (|L| + 1)·18 ≤ 19·logCap`. -/
def fullBadCount : ℕ := 19 * logCap

/-- Units of `2^-139` charged to `fullBadCount / 2^256`: `1` at `logCap = 2^96`, `152` at `logCap = 2^120`. -/
def fullBadUnits : ℕ := if logCap ≤ 2 ^ 96 then 1 else 152

theorem not_fullBad_nil : ¬ FullBad [] := by
  rintro (h | h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj

/-- A prefix of a log without bad events has none. -/
theorem not_fullBad_of_append {L L₂ : Log} (h : ¬ FullBad (L ++ L₂)) : ¬ FullBad L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-- The structured reference windows of a query, as a finite set (`≤ 7` elements). -/
def winsF (q : ByteArray) : Finset Digest :=
  if q.size ≤ queryCap then
    ((refOffsets q.size).filter fun k => decide (k + 32 ≤ q.size)).toFinset.image (win q)
  else ∅

theorem mem_winsF {v : Digest} {q : ByteArray} : v ∈ winsF q ↔ InWins v q := by
  unfold winsF InWins
  split_ifs with h
  · simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hmem, hk⟩, rfl⟩; exact ⟨h, k, hmem, hk, rfl⟩
    · rintro ⟨-, k, hmem, hk, rfl⟩; exact ⟨k, ⟨hmem, hk⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', -⟩; exact h h'

theorem card_winsF_le (q : ByteArray) : (winsF q).card ≤ 18 := by
  unfold winsF
  split_ifs with h
  · refine Finset.card_image_le.trans ?_
    refine (List.toFinset_card_le _).trans ?_
    exact (List.length_filter_le _ _).trans (by simp [refOffsets])
  · simp

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **The bad answers of a fresh query**: at most `|L| + (|L| + 1)·18`. -/
theorem full_bad_step_le {L : Log} {q : ByteArray} (hb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst) :
    (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤
      L.length + (L.length + 1) * 18 := by
  set A := (L.map Prod.snd).toFinset
  set B := L.toFinset.biUnion fun e => winsF e.1
  set B' := winsF q
  have hA : A.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hB : B.card ≤ L.length * 18 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_winsF_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB' : B'.card ≤ 18 := card_winsF_le q
  have hn1 : (L.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inl h)
  have hn2 : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ WinHit L := fun h => hb (Or.inr (Or.inr h))
  have hsub : (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])) ⊆ A ∪ B ∪ B' := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union]
    rcases ha with h1 | h2 | ⟨i, j, hij, hj, hm⟩
    · exfalso
      apply h1
      rw [List.map_append, List.nodup_append]
      refine ⟨hn1, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hq hx
    · left; left
      by_contra hA'
      apply h2
      rw [List.map_append, List.nodup_append]
      refine ⟨hn2, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hA' (List.mem_toFinset.mpr hx)
    · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
      rw [hlen] at hj
      by_cases hjL : j < L.length
      · refine absurd ⟨i, j, hij, hjL, ?_⟩ hw
        rwa [List.getElem_append_left hjL, List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj' : j = L.length := by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm
        by_cases hiL : i < L.length
        · rw [List.getElem_append_left hiL] at hm
          left; right
          exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hiL),
            mem_winsF.mpr hm⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          right
          exact mem_winsF.mpr hm
  calc (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card
      ≤ (A ∪ B ∪ B').card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + B'.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ L.length + (L.length + 1) * 18 := by nlinarith

open Classical in
/-- **`full_bad_step_frac`**: below `logCap`, at most `fullBadCount` answers are bad (for any `logCap`). -/
theorem full_bad_step_frac {L : Log} {q : ByteArray} (hb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst)
    (hl : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount :=
  (full_bad_step_le hb hq).trans (by unfold fullBadCount; omega)

/-- The hash term in units of `2^-139` (`1` at `logCap = 2^96`, `152` at `logCap = 2^120`). -/
theorem full_badCount_div_le_units :
    (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount fullBadUnits
  split_ifs with h
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (logCap : ℝ≥0) ≤ 2 ^ 96 := by exact_mod_cast h
    calc ((19 * logCap : ℕ) : ℝ≥0) = (19 : ℝ≥0) * logCap := by push_cast; rfl
      _ ≤ 19 * 2 ^ 96 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * (2 : ℝ≥0)⁻¹ ^ 139 * 2 ^ 256 := by norm_num
  · unfold logCap
    rw [div_le_iff₀ (by positivity)]
    norm_num

/-- The hash term is at most `152·2^-139` (holds for both `logCap = 2^96` and `logCap = 2^120`). -/
theorem full_badCount_div_le : (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ 152 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount logCap
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Lvm.FS

end ScopeFullMerkleLog

section ScopeSubfield32Inverse



set_option autoImplicit false
namespace Lvm6.Subfield32

theorem change_append (xs ys : List Shear) (n : Nat) :
    change (xs ++ ys) n = change ys (change xs n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih (x.run n)

theorem change_inverse (xs : List Shear) (h : ∀ s ∈ xs, s.Good) (n : Nat) :
    change xs.reverse (change xs n) = n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, change_append, change]
    rw [ih (fun a ha => h a (by simp [ha])), x.invol (h x (by simp))]

def decode (v : Nat) : Nat := change gates.reverse v

theorem decode_encode (v : Nat) : decode (encode v) = v :=
  change_inverse gates gates_good v

theorem encode_decode (v : Nat) : encode (decode v) = v := by
  have h := change_inverse gates.reverse (fun s hs => gates_good s (List.mem_reverse.mp hs)) v
  simpa only [List.reverse_reverse, encode, decode] using h

theorem decode_point {v : Nat} (h : v < 2^64) : decode (point v).toBitVec.toNat = v := by
  change decode ((BitVec.ofNat 64 (encode v)).toNat) = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encode_bounded h), decode_encode]

theorem point_injOn_N {n : Nat} (h : n ≤ 64) : Set.InjOn point (Set.Iio (2^n)) := by
  intro a ha b hb e
  apply point_injOn (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h))
    (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) h)) e

end Lvm6.Subfield32

end ScopeSubfield32Inverse

section ScopeTruncatedMerkleCollision



set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.TruncatedMerkle

open RecursionFast
open Lvm.FS (win)
open scoped NNReal

/-- Use one decision procedure for the abstract and concrete counting lemmas. -/
noncomputable def satisfying {A : Type} [Fintype A] (p : A → Prop) : Finset A :=
  @Finset.filter A p (fun a => Classical.propDecidable (p a)) Finset.univ

@[simp] theorem mem_satisfying {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ satisfying p ↔ p a := by
  simp [satisfying]

open Classical in
theorem card_fiber_le {A B C : Type} [Fintype A] [Fintype C]
    (project : A → B) (tail : A → C) (target : B)
    (full : ∀ a b, project a = project b → tail a = tail b → a = b) :
    (satisfying fun a => project a = target).card ≤ Fintype.card C := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn tail (fun _ _ => Finset.mem_univ _)
  intro a ha b hb h
  exact full a b ((mem_satisfying _ _ |>.mp ha).trans (mem_satisfying _ _ |>.mp hb).symm) h

/-- Fiber cardinality of `trimDigest` (`2^28` for 228-bit `P17`/`Pure-Leaf_16` at `2^96`, `1` for full 256-bit at `2^120`). -/
def trimFiberCap : ℕ := if Lvm6.Params17BS.logCapBits = 96 then 2 ^ 28 else 1

theorem card_trailing_bits : Fintype.card ((Fin 3 → Fin 256) × Fin 16) = 2 ^ 28 := by
  simp

attribute [local irreducible] Finset.univ

open Classical in
theorem card_trim_fiber (target : Digest) :
    (satisfying fun a : Digest => trimDigest a = target).card ≤ trimFiberCap := by
  unfold trimDigest trimFiberCap
  split_ifs with h96
  · exact (card_fiber_le (A := Digest) (B := Digest) (C := (Fin 3 → Fin 256) × Fin 16)
      trimDigest228 trailingBits target (fun _ _ => restore228_injective)).trans card_trailing_bits.le
  · exact (card_fiber_le (A := Digest) (B := Digest) (C := Unit)
      id (fun _ => ()) target (fun _ _ h _ => h)).trans (by simp)

open Classical in
theorem card_project_fiber (q : ByteArray) (target : Digest) :
    (satisfying fun a : Digest => projectAnswer q a = target).card ≤ trimFiberCap :=
  card_trim_fiber target

open Classical in
/-- A projected preimage is referenced only as one of the children of a
64-byte query. -/
noncomputable def referenced (q : ByteArray) : Finset Digest :=
  if q.size = 64 then {trimDigest (win q 0), trimDigest (win q 32)} else ∅

theorem card_referenced (q : ByteArray) : (referenced q).card ≤ 2 := by
  classical
  unfold referenced
  split
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

open Classical in
noncomputable def exposed (L : Log) (q : ByteArray) : Finset Digest :=
  ((L.map fun e => projectAnswer e.1 e.2).toFinset ∪
    L.toFinset.biUnion fun e => referenced e.1) ∪ referenced q

theorem card_exposed (L : Log) (q : ByteArray) :
    (exposed L q).card ≤ L.length + (L.length + 1) * 2 := by
  classical
  have ans : ((L.map fun e => projectAnswer e.1 e.2).toFinset).card ≤ L.length :=
    (List.toFinset_card_le _).trans (by simp)
  have refs : (L.toFinset.biUnion fun e => referenced e.1).card ≤ L.length * 2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_referenced e.1).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have union := Finset.card_union_le ((L.map fun e => projectAnswer e.1 e.2).toFinset)
    (L.toFinset.biUnion fun e => referenced e.1)
  have final := Finset.card_union_le
    ((L.map fun e => projectAnswer e.1 e.2).toFinset ∪ L.toFinset.biUnion fun e => referenced e.1)
    (referenced q)
  unfold exposed
  have own := card_referenced q
  omega

open Classical in
theorem card_filter_mem_le {A B : Type} [Fintype A] (project : A → B)
    (values : Finset B) (k : Nat)
    (arity : ∀ b, (satisfying fun a => project a = b).card ≤ k) :
    (satisfying fun a => project a ∈ values).card ≤ values.card * k := by
  let hits := values.biUnion (fun v => satisfying fun a => project a = v)
  have incl : (satisfying fun a => project a ∈ values) ⊆ hits := by
    intro a ha
    apply Finset.mem_biUnion.mpr
    have h : project a ∈ values := (mem_satisfying (fun x : A => project x ∈ values) a).mp ha
    exact ⟨project a, h, by simp⟩
  exact (Finset.card_le_card incl).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => arity v)

open Classical in
theorem card_projected_exposures (L : Log) (q : ByteArray) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => projectAnswer q a ∈ exposed L q).card ≤ 3 * logCap * trimFiberCap := by
  have cap : (exposed L q).card ≤ 3 * logCap := by
    have := card_exposed L q
    omega
  calc
    _ ≤ (exposed L q).card * trimFiberCap :=
      card_filter_mem_le (A := Digest) (B := Digest) (projectAnswer q) (exposed L q)
        trimFiberCap (card_project_fiber q)
    _ ≤ 3 * logCap * trimFiberCap := Nat.mul_le_mul_right _ cap

end Multiproof.TruncatedMerkle

end ScopeTruncatedMerkleCollision

section ScopeTruncatedMerkleBad


set_option autoImplicit false
set_option maxRecDepth 1500
attribute [local irreducible] Finset.univ

namespace Multiproof.TruncatedMerkle

open RecursionFast
open scoped NNReal

/-- An interior answer hits a logical child value that was referenced
before or by the entry itself. -/
def ChildHit (L : Log) : Prop :=
  ∃ i j : Nat, ∃ (hij : i ≤ j) (hj : j < L.length),
    logicalAnswer L[j] ∈ referenced (L[i]'(by omega)).1

def ProjectedBad (L : Log) : Prop := ¬ (L.map logicalAnswer).Nodup ∨ ChildHit L

def Bad (L : Log) : Prop := Lvm.FS.FullBad L ∨ ProjectedBad L

theorem not_projectedBad_nil : ¬ ProjectedBad [] := by
  rintro (h | ⟨i,j,hij,hj,_⟩)
  · exact h List.nodup_nil
  · simp at hj

theorem not_bad_nil : ¬ Bad [] := fun h =>
  h.elim Lvm.FS.not_fullBad_nil not_projectedBad_nil

theorem not_projectedBad_of_append {L suffix : Log} (h : ¬ ProjectedBad (L ++ suffix)) :
    ¬ ProjectedBad L := by
  rintro (dup | ⟨i,j,hij,hj,hit⟩)
  · apply h
    left
    rw [List.map_append]
    exact fun nd => dup nd.of_append_left
  · have hi : i < L.length := hij.trans_lt hj
    apply h
    right
    refine ⟨i,j,hij,by simp only [List.length_append]; omega,?_⟩
    rwa [List.getElem_append_left hj,List.getElem_append_left hi]

theorem not_bad_of_append {L suffix : Log} (h : ¬ Bad (L ++ suffix)) : ¬ Bad L :=
  fun pref => pref.elim
    (Lvm.FS.not_fullBad_of_append (fun full => h (Or.inl full)))
    (not_projectedBad_of_append (fun full => h (Or.inr full)))

open Classical in
theorem projectedBad_snoc_exposed {L : Log} {q : ByteArray} {a : Digest}
    (old : ¬ ProjectedBad L) (new : ProjectedBad (L ++ [(q,a)])) :
    projectAnswer q a ∈ exposed L q := by
  unfold exposed
  simp only [Finset.mem_union]
  rcases new with dup | ⟨i,j,hij,hj,hit⟩
  · left
    left
    by_contra miss
    apply dup
    rw [List.map_append,List.nodup_append]
    refine ⟨Classical.byContradiction (fun h => old (Or.inl h)),by simp,?_⟩
    intro x hx y hy xy
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
    subst hy; subst xy
    exact miss (List.mem_toFinset.mpr hx)
  · have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
    by_cases oldAnswer : j < L.length
    · have hi : i < L.length := hij.trans_lt oldAnswer
      apply (old (Or.inr ⟨i,j,hij,oldAnswer,?_⟩)).elim
      rwa [List.getElem_append_left oldAnswer,List.getElem_append_left hi] at hit
    · have last : j = L.length := by omega
      subst j
      rw [List.getElem_concat_length rfl] at hit
      by_cases oldQuery : i < L.length
      · rw [List.getElem_append_left oldQuery] at hit
        left
        right
        exact Finset.mem_biUnion.mpr ⟨L[i],List.mem_toFinset.mpr (List.getElem_mem oldQuery),hit⟩
      · have last : i = L.length := by omega
        subst i
        rw [List.getElem_concat_length rfl] at hit
        exact Or.inr hit

theorem card_added_bad {L : Log} {q : ByteArray} (old : ¬ ProjectedBad L) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => ProjectedBad (L ++ [(q,a)])).card ≤ 3 * logCap * trimFiberCap := by
  refine (Finset.card_le_card ?_).trans (card_projected_exposures L q hlen)
  intro a h
  exact (mem_satisfying (fun b : Digest => projectAnswer q b ∈ exposed L q) a).mpr
    (projectedBad_snoc_exposed old ((mem_satisfying (fun b : Digest => ProjectedBad (L ++ [(q,b)])) a).mp h))

open Classical in
theorem card_declared_bad {L : Log} {q : ByteArray} (old : ¬ Bad L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => Bad (L ++ [(q,a)])).card ≤ Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap := by
  let regular : Finset Digest := satisfying fun a => Lvm.FS.FullBad (L ++ [(q,a)])
  let extra : Finset Digest := satisfying fun a => ProjectedBad (L ++ [(q,a)])
  have both : (satisfying fun a : Digest => Bad (L ++ [(q,a)])) = regular ∪ extra := by
    ext a
    simp only [mem_satisfying, Finset.mem_union, regular, extra, Bad]
  have left : regular.card ≤ Lvm.FS.fullBadCount := by
    change (Finset.univ.filter fun a : Digest => Lvm.FS.FullBad (L ++ [(q,a)])).card ≤ Lvm.FS.fullBadCount
    exact Lvm.FS.full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  rw [both]
  exact (Finset.card_union_le regular extra).trans
    (Nat.add_le_add left (card_added_bad (fun h => old (Or.inr h)) hlen))

theorem ledger_slack :
    (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
      ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  have hlog : logCap ≤ 2 ^ Lvm6.Params17BS.logCapBits := by
    unfold logCap Lvm6.Params17BS.logCapBits; norm_num
  have hbound : Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap ≤
      19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap := by
    unfold Lvm.FS.fullBadCount
    exact Nat.add_le_add (Nat.mul_le_mul_left 19 hlog) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlog))
  have hboundR : ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) ≤
      ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap : Nat) : ℝ≥0) :=
    Nat.cast_le.mpr hbound
  calc (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
        ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256
      ≤ (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
        ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256 := by
          gcongr
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [div_eq_mul_inv]
          norm_num [trimFiberCap, Lvm6.Params17BS.logCapBits, ← NNReal.coe_le_coe]

end Multiproof.TruncatedMerkle

end ScopeTruncatedMerkleBad
end BroadPackedBundle0078

section BroadLvmLog
namespace Lvm.FS

open RecursionFast

abbrev Bad := Multiproof.TruncatedMerkle.Bad

def badCount : Nat := fullBadCount + 3 * logCap * Multiproof.TruncatedMerkle.trimFiberCap

theorem not_bad_nil : ¬ Bad [] := Multiproof.TruncatedMerkle.not_bad_nil

theorem not_bad_of_append {L L₂ : Log} (h : ¬ Bad (L ++ L₂)) : ¬ Bad L :=
  Multiproof.TruncatedMerkle.not_bad_of_append h

open Classical in
theorem bad_step_frac {L : Log} {q : ByteArray}
    (h : ¬ Bad L) (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)])).card ≤ badCount :=
  Multiproof.TruncatedMerkle.card_declared_bad h fresh hlen

open scoped NNReal in
theorem badCount_div_le : (badCount : ℝ≥0) / 2 ^ 256 ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  have hlog : logCap ≤ 2 ^ Lvm6.Params17BS.logCapBits := by
    unfold logCap Lvm6.Params17BS.logCapBits; norm_num
  have hbound : badCount ≤
      19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * Multiproof.TruncatedMerkle.trimFiberCap := by
    unfold badCount fullBadCount
    exact Nat.add_le_add (Nat.mul_le_mul_left 19 hlog) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlog))
  rw [div_le_iff₀ (by positivity)]
  calc (badCount : ℝ≥0)
      ≤ ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * Multiproof.TruncatedMerkle.trimFiberCap : Nat) : ℝ≥0) :=
        Nat.cast_le.mpr hbound
    _ ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ 256 := by
        unfold Multiproof.TruncatedMerkle.trimFiberCap Lvm6.Params17BS.logCapBits
        norm_num

end Lvm.FS
end BroadLvmLog
