import PackedBundle0160
import LvmWhirParamsJ
import PackedBundle0172Part1
import PackedBundle0145
import PackedBundle0116Part1
import PackedBundle0116
import PackedBundle0123
import PackedBundle0120Part2

section ScopeLvmWhirSpecR



-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirSpecR

section ScopeLvm6WhirNum2
-- New for lvm6 (WP W1). The OOD, query and final-query escapes of the deployed levels are at most
-- `εI = 7·2^-131` when PARAM admits their rows (`Lvm6Params.listOK`'s `C(ℓ, 2)·(κ + k)` at the OOD
-- grind, `queryMsgOK`'s `8(A−1)^w 2^128 + 8(w+1)ℓ' n^w ≤ 7·2^g n^w` at the query grind), for the
-- `TailIface`/`FinIface` instances of `Lvm6WhirCode` at `|E2| = 2^128`.



/-!
# The deployed groups' escapes (W1)

* `adm_le`: an admitted row `8c ≤ 7·2^g` has `2^-g · c / 2^128 ≤ εI` (from `Params.group_le_εI`).
* `qry_le`: the query message's form `2^-g ((w+1)ℓ'/2^128 + ((A−1)/n)^w) ≤ εI` from `queryMsgOK`.
* **`eOod_tailE2_le`**, **`eQry_tailE2_le`**, **`eFin_finE2_le`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters
open scoped ENNReal NNReal

/-- An admitted row's escape is at most `εI`. -/
theorem adm_le {c g : ℕ} (h : Lvm6.Params.admits c g = true) :
    (2 : ℝ≥0∞)⁻¹ ^ g * (c : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have hn := Lvm6.Params.group_le_εI h
  have hc : ((((c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) : ℝ≥0)) : ℝ≥0∞) ≤
      (((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0)) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  rw [div_eq_mul_inv, show ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 by norm_num, ENNReal.inv_pow, pow_add]
  ring

set_option maxRecDepth 4000 in
/-- **The query message's escape** from PARAM's integer form (`B = A − 1`). -/
theorem qry_le {n w ℓ' B g : ℕ} (hn : 0 < n)
    (h : 32 * B ^ w * 2 ^ 128 + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((((w + 1) * ℓ' : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  set a : ℕ := (w + 1) * ℓ'
  have hcast : (32 : ℝ) * (B : ℝ) ^ w * (2 : ℝ) ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w ≤
      25 * (2 : ℝ) ^ g * (n : ℝ) ^ w := by
    have : ((32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w : ℕ) : ℝ) ≤ ((25 * 2 ^ g * n ^ w : ℕ) : ℝ) := by
      exact_mod_cast (show 32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w ≤ 25 * 2 ^ g * n ^ w by
        simpa [a, mul_assoc] using h)
    push_cast at this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hnR w
  have hQ : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hP : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have key : (2 : ℝ)⁻¹ ^ g * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ 25 * (2 : ℝ)⁻¹ ^ 133 := by
    rw [div_pow, div_add_div _ _ hQ.ne' hN.ne', inv_pow, inv_pow, ← div_eq_inv_mul,
      div_div, div_le_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 133 = 32 * 2 ^ 128 := by norm_num
    rw [e]
    have hmul := mul_le_mul_of_nonneg_right hcast hQ.le
    calc (a : ℝ) * (n : ℝ) ^ w + 2 ^ 128 * (B : ℝ) ^ w
        = ((32 * (B : ℝ) ^ w * 2 ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w) * 2 ^ 128) /
            (32 * 2 ^ 128) := by field_simp; ring
      _ ≤ (25 * (2 : ℝ) ^ g * (n : ℝ) ^ w * 2 ^ 128) / (32 * 2 ^ 128) := by gcongr
      _ = 25 * (32 * 2 ^ 128)⁻¹ * (2 ^ 128 * (n : ℝ) ^ w * 2 ^ g) := by field_simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : (2 : ℝ≥0∞)⁻¹ ^ g * (((a : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

/-- **The OOD group's escape** at a deployed level, from PARAM's admitted row `C(L', 2)·(ko + 1)`. -/
theorem eOod_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst : ℕ)
    (hadm : Lvm6.Params.admits (Lst.choose 2 * (ko + 1)) g = true) :
    eOod (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eOod
  rw [card_E2]
  exact adm_le hadm

/-- **The query message's escape** at a deployed level, from PARAM's `queryMsgOK` form. -/
theorem eQry_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * Lst * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eQry (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst A ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eQry
  rw [card_E2]
  exact qry_le (by positivity) hq

/-- **The final position group's escape**, from PARAM's `queryMsgOK` form with no next list. -/
theorem eFin_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eFin (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) g A ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have := qry_le (n := 2 ^ h) (by positivity) hq
  simp only [mul_zero, Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

end Lvm6.Whir

end ScopeLvm6WhirNum2

section ScopeLvm6WhirWeights
-- New for lvm6 (WP W1). The deployed verifier's weights (FORMAT6 v2.2.1 §6.6) as a `WtIface E2`:
-- a weight is `(κ, Φ)`, meaning the claim `Σ_u Σ_c Φ(u ++ c) · lowMsg_κ(U_u)(c)` on a tuple `U`
-- (leanVM `tclaim`); a fold evaluates `Φ`'s first variable at `α` (as `foldFn`); the glue adds the
-- OOD weight `λ·eq(z, ·)` and the queries' weights `λ^(k+2)·∏_i ((1 − y_i) + y_i Ŵ_i(x_k))`
-- (leanVM `eqEval`, `colFactor`/`inducedWeight`). The level's admitted weights are those with its
-- `κ` and `Φ` affine in each variable (`wokE`); with them the ladder's weight facts hold
-- (`hWH`, `hglue`, `den_wGlue`). After leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/
-- {Weights,State,Tuple}.lean` @ fdb317982.




/-!
# The deployed weights (W1)

* `bl u`: a cube point as a list of `0`/`1`; `sum_cube_succ`.
* `denE κ Φ`, **`WtE`**: the weights, `den_wFold` (folding = `foldFn`).
* `prodL a n y = ∏_{i<n} a_i(y_i)`; `MA_prodL`; `eqL z`, `colL h x`: the OOD and query weights.
* `wGlueE`: the verifier's glue at a deployed level; **`den_wGlueE`**: it means `glued (tailE2 …)`.
* `wokE κ m w`: `w.1 = κ` and `w.2` affine in each of its `m + κ` variables; `hWH_E`, `hglue_E`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir Polynomial Finset

/-! ## Cube points as lists -/

/-- A cube point as a list of `0`/`1` values. -/
noncomputable def bl {n : ℕ} (u : Fin n → Bool) : List E2 := List.ofFn fun i ↦ if u i then 1 else 0

theorem bl_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bl (Fin.cons b u : Fin (n + 1) → Bool) = (if b then 1 else 0) :: bl u := by
  simp [bl, List.ofFn_succ]

theorem bl_zero (u : Fin 0 → Bool) : bl u = [] := rfl

theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : (Fin (m + 1) → Bool) → M) :
    ∑ v, f v = ∑ u, f (Fin.cons false u) + ∑ u, f (Fin.cons true u) := by
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-! ## The weights -/

/-- **A deployed weight's meaning**: `U ↦ Σ_u Σ_c Φ(u ++ c)·lowMsg_κ(U_u)(c)`. -/
noncomputable def denE {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) : Tup E2 m →ₗ[E2] E2 where
  toFun U := ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, Φ (bl u ++ bl c) * lowMsgF κ (U u) c
  map_add' U V := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a U := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The verifier's fold of a weight's table by `α`. -/
noncomputable def foldTab (Φ : List E2 → E2) (α : E2) : List E2 → E2 :=
  fun x ↦ (1 - α) * Φ (0 :: x) + α * Φ (1 :: x)

theorem denE_join {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (P G : Tup E2 m) :
    denE (m := m + 1) κ Φ (joinT P G) =
      ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, (Φ (0 :: (bl u ++ bl c)) * lowMsgF κ (P u) c +
        Φ (1 :: (bl u ++ bl c)) * lowMsgF κ (G u) c) := by
  show (∑ v : Fin (m + 1) → Bool, ∑ c : Fin κ → Bool,
    Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c) = _
  rw [sum_cube_succ (fun v ↦ ∑ c : Fin κ → Bool, Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [joinT_false, joinT_true, bl_cons, bl_cons]
  simp only [Bool.false_eq_true, if_false, if_true, List.cons_append]

theorem denE_fold {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (α : E2) :
    denE (m := m) κ (foldTab Φ α) = foldFn (denE (m := m + 1) κ Φ) α := by
  refine LinearMap.ext fun P ↦ ?_
  rw [foldFn_apply]
  have hl : (inlT P : Tup E2 (m + 1)) = joinT P 0 := rfl
  have hr : (inrT P : Tup E2 (m + 1)) = joinT 0 P := rfl
  rw [hl, hr, denE_join, denE_join]
  show (∑ u : Fin m → Bool, ∑ c : Fin κ → Bool,
    foldTab Φ α (bl u ++ bl c) * lowMsgF κ (P u) c) = _
  simp only [Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero, add_zero, zero_add, Finset.mul_sum,
    ← Finset.sum_add_distrib, foldTab]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- **The deployed weights** as the verifier holds them. -/
noncomputable def WtE : WtIface E2 where
  Wt _ := ℕ × (List E2 → E2)
  den w := denE w.1 w.2
  wFold w α := (w.1, foldTab w.2 α)
  den_wFold w α := denE_fold w.1 w.2 α

theorem wFolds_fst {m : ℕ} : ∀ (j : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    (wFolds WtE j rs w).1 = w.1
  | 0, _, _ => rfl
  | j + 1, rs, w => wFolds_fst (m := m) j rs.tail _

/-! ## Multiaffine tables -/

theorem MA_add : ∀ {n : ℕ} {f g : List E2 → E2}, MA n f → MA n g → MA n fun x ↦ f x + g x
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, hf, hg => ⟨fun X x ↦ by simp only []; rw [hf.1 X x, hg.1 X x]; ring,
      fun X ↦ MA_add (hf.2 X) (hg.2 X)⟩

theorem MA_mul_const : ∀ {n : ℕ} {f : List E2 → E2} (a : E2), MA n f → MA n fun x ↦ a * f x
  | 0, _, _, _ => trivial
  | n + 1, _, a, hf => ⟨fun X x ↦ by simp only []; rw [hf.1 X x]; ring,
      fun X ↦ MA_mul_const a (hf.2 X)⟩

theorem MA_zero : ∀ (n : ℕ), MA n fun _ : List E2 ↦ (0 : E2)
  | 0 => trivial
  | n + 1 => ⟨fun _ _ ↦ by ring, fun _ ↦ MA_zero n⟩

theorem MA_sum {ι : Type} (s : Finset ι) {n : ℕ} (f : ι → List E2 → E2)
    (hf : ∀ i ∈ s, MA n (f i)) : MA n fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MA_zero n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact MA_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem MA.fold {n : ℕ} {Φ : List E2 → E2} (h : MA (n + 1) Φ) (α : E2) : MA n (foldTab Φ α) := by
  have : foldTab Φ α = fun x ↦ Φ (α :: x) := funext fun x ↦ (h.1 α x).symm
  rw [this]
  exact h.2 α

/-- `∏_{i<n} a_i(y_i)`. -/
noncomputable def prodL (a : ℕ → E2 → E2) : ℕ → List E2 → E2
  | 0, _ => 1
  | n + 1, y => a 0 (y.headD 0) * prodL (fun i ↦ a (i + 1)) n y.tail

/-- A product of affine factors is multiaffine. -/
theorem MA_prodL : ∀ (n : ℕ) (a : ℕ → E2 → E2), (∀ i X, a i X = (1 - X) * a i 0 + X * a i 1) →
    MA n (prodL a n)
  | 0, _, _ => trivial
  | n + 1, a, ha => ⟨fun X x ↦ by simp only [prodL, List.headD_cons, List.tail_cons]; rw [ha 0 X]; ring,
      fun X ↦ by
        simp only [prodL, List.headD_cons, List.tail_cons]
        exact MA_mul_const _ (MA_prodL n _ fun i ↦ ha (i + 1))⟩

theorem bl_succ {n : ℕ} (w : Fin (n + 1) → Bool) :
    bl w = (if w 0 then 1 else 0) :: bl (fun i : Fin n ↦ w i.succ) := by
  simp [bl, List.ofFn_succ]

theorem prodL_bl : ∀ (n : ℕ) (a : ℕ → E2 → E2) (w : Fin n → Bool),
    prodL a n (bl w) = ∏ i : Fin n, a i (if w i then 1 else 0)
  | 0, _, _ => by simp [prodL]
  | n + 1, a, w => by
    rw [bl_succ, prodL, List.headD_cons, List.tail_cons, prodL_bl n _ _, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]

/-! ## The OOD and query weights -/

/-- The OOD weight `eq(z, y) = ∏_i (z_i y_i + (1 − z_i)(1 − y_i))`. -/
noncomputable def eqL {ν : ℕ} (z : Fin ν → E2) : List E2 → E2 :=
  prodL (fun i X ↦ (if h : i < ν then z ⟨i, h⟩ else 0) * X +
    (1 - if h : i < ν then z ⟨i, h⟩ else 0) * (1 - X)) ν

/-- The query weight at position `x`: `∏_{i<κ} ((1 − y_i) + y_i Ŵ_i(K(x)))`. -/
noncomputable def colL (κ : ℕ) (x : ℕ) : List E2 → E2 :=
  prodL (fun i X ↦ (1 - X) + X * algebraMap K E2 (normVanishingAt i (K.ofBits x))) κ

theorem MA_eqL {ν : ℕ} (z : Fin ν → E2) : MA ν (eqL z) :=
  MA_prodL ν _ fun i X ↦ by ring

theorem MA_colL (κ x : ℕ) : MA κ (colL κ x) :=
  MA_prodL κ _ fun i X ↦ by ring

/-! ## The glue -/

theorem lowMsgF_msgPolyF {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E2) :
    lowMsgF κ (msgPolyF κ g) = g := by
  have := lowMsgF_msgPolyF_add hκ g 0
  rwa [mul_zero, add_zero] at this

/-- The current level's weight on a next tuple's polynomial reads its message. -/
theorem denE_phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64)
    (Φ : List E2 → E2) (U : Tup E2 (0 + ℓ')) :
    denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) =
      ∑ w : Fin (ko + 1) → Bool, Φ (bl w) * keyE κ' ℓ' ko hκ U w := by
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    phiE_apply, lowMsgF_msgPolyF hko]

/-- The OOD functional is the weight `eqL z` on the message. -/
theorem mleEval_eq_sum {ν : ℕ} (z : Fin ν → E2) (g : (Fin ν → Bool) → E2) :
    mleEval z g = ∑ w, g w * eqL z (bl w) := by
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [eqL, prodL_bl]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  by_cases hw : w i <;> simp [hw]

/-- A query's functional is the weight `colL` on the message. -/
theorem evx_phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64) (h : ℕ)
    (hh : h ≤ 64) (x : Fin (2 ^ h)) (U : Tup E2 (0 + ℓ')) :
    evx (domE h hh) x (phiE κ' ℓ' ko hκ U) =
      ∑ w : Fin (ko + 1) → Bool, keyE κ' ℓ' ko hκ U w * colL (ko + 1) x (bl w) := by
  simp only [evx, LinearMap.coe_mk, AddHom.coe_mk, phiE_apply, msgPolyF, eval_finsetSum,
    eval_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [colL, prodL_bl]
  show (Polynomial.map (algebraMap K E2) (novel (bitsToNat w))).eval
      (algebraMap K E2 (K.ofBits x)) = _
  rw [eval_map, eval₂_at_apply, eval_novel, novelAt_bitsToNat hko, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hw : w i <;> simp [hw]

/-- The next tuples' lanes and messages as one message (`keyE`'s order). -/
def splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool) ≃ (Fin (ko + 1) → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hκ)) (Equiv.refl Bool))

theorem keyE_splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (p : (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool)) :
    keyE κ' ℓ' ko hκ U (splitE κ' ℓ' ko hκ p) = lowMsgF κ' (U p.1) p.2 := by
  obtain ⟨u, c⟩ := p
  simp [keyE, splitE, Equiv.arrowCongr_apply]

theorem splitE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (u : Fin (0 + ℓ') → Bool)
    (c : Fin κ' → Bool) (j : Fin (ko + 1)) :
    splitE κ' ℓ' ko hκ (u, c) j =
      if h : (j : ℕ) < 0 + ℓ' then u ⟨j, h⟩ else c ⟨j - (0 + ℓ'), by have := j.isLt; omega⟩ := by
  simp only [splitE, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  by_cases h : (j : ℕ) < 0 + ℓ'
  · rw [dif_pos h, show (Fin.cast hκ.symm j : Fin (0 + ℓ' + κ')) = Fin.castAdd κ' ⟨j, h⟩ from
      Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [dif_neg h, show (Fin.cast hκ.symm j : Fin (0 + ℓ' + κ')) =
      Fin.natAdd (0 + ℓ') ⟨j - (0 + ℓ'), by have := j.isLt; omega⟩ from Fin.ext (by simp; omega),
      finSumFinEquiv_symm_apply_natAdd]
    rfl

theorem bl_splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (p : (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool)) :
    bl (splitE κ' ℓ' ko hκ p) = bl p.1 ++ bl p.2 := by
  obtain ⟨u, c⟩ := p
  refine List.ext_getElem (by simp only [bl, List.length_ofFn, List.length_append]; omega)
    fun i h1 h2 ↦ ?_
  have hlen : (bl u).length = 0 + ℓ' := by simp [bl]
  simp only [bl, List.length_ofFn] at h1
  rw [show (bl (splitE κ' ℓ' ko hκ (u, c)))[i] =
      if splitE κ' ℓ' ko hκ (u, c) ⟨i, h1⟩ then 1 else 0 by simp only [bl, List.getElem_ofFn],
    splitE_apply]
  by_cases hi : i < 0 + ℓ'
  · rw [dif_pos hi, List.getElem_append_left (by rw [hlen]; exact hi)]
    simp [bl]
  · rw [dif_neg hi, List.getElem_append_right (by rw [hlen]; omega)]
    simp only [bl, List.getElem_ofFn, List.length_ofFn]

/-- A weight on next tuples, reindexed by the one message. -/
theorem denE_eq_sum_key (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (Ψ : List E2 → E2)
    (U : Tup E2 (0 + ℓ')) :
    denE (m := 0 + ℓ') κ' Ψ U = ∑ w : Fin (ko + 1) → Bool, Ψ (bl w) * keyE κ' ℓ' ko hκ U w := by
  rw [← (splitE κ' ℓ' ko hκ).sum_comp, Fintype.sum_prod_type]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, keyE_splitE, bl_splitE]

/-- **The verifier's glue** at a deployed level: the running weight, the OOD weight, the queries'. -/
noncomputable def wGlueE (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * eqL o.z y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * colL (ko + 1) (o.ps k) y)

/-- **The glue means `glued`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueE (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut E2 ko t (2 ^ h)) :
    WtE.den (wGlueE κ' ℓ' ko t h w o) =
      glued (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE, add_mul, Finset.sum_mul]
  ring_nf

/-! ## The admitted weights -/

/-- **The weights a level admits**: its `κ`, and a table affine in each of the `m + κ` variables. -/
def wokE (κ m : ℕ) (w : WtE.Wt (0 + m)) : Prop := w.1 = κ ∧ MA (m + κ) w.2

end Lvm6.Whir

end ScopeLvm6WhirWeights

section ScopeLvm6XDescW
-- lvm6 X6b (X4 §4 items 1–2, X5 §3 `goodL`): the descent's hypotheses against W1's deployed instance. The
-- level domain `domE` is X4's `K(ptK j)` (`hdom`), `E2` has the `K`-basis `basisE2`, `descD_correct` at the deployed
-- levels (`descD_correctE`), and the price of X4's `GoodL`: W1's fold escapes together with the MCA exceptional pairs
-- cost no more than the escapes alone (`card_foldEsc_union_excSet_le`). New.




/-!
# The descent at W1's deployed levels

* **`domE_ptK`** (`hdom`): W1's position `p` of a level is `algebraMap K E2 (ptK p)` (definitional).
* **`basisE2`**: the `K`-basis `(1, X)` of `E2 = K[X]/(X² + gX + 1)` (Mathlib's `QuadraticAlgebra.basis`).
* **`descD_correctE`**: X4's `descD_correct` with `F = E2`, `dom = domE h`, `b = basisE2`: no deployed hypothesis
  left but the level's own (`GoodL`, the start tuple and its agreement).
* **`foldBadR_union_excSet_subset`**, **`card_foldBadR_union_le`**: `lem:fold-list`'s count already covers the
  exceptional pairs: `foldBadR ∪ excSet(g, f) ⊆ excSet(g, f) ∪ ⋃ B2`, so the union has at most
  `|excSet| + 2 jl n (A − 1) d |F|` pairs.
* **`card_foldEsc_union_excSet_le`**: W1's round escape `foldEsc` joined with the pairs X4's `GoodL` excludes at the
  same threshold is within W1's per-round bound `nAff + 2 jl n (A − 1) d |F|` (`card_foldEsc_le`). A round
  specification whose escape is this union (and whose invariant records `(α, β) ∉ excSet`) costs W1's ledger
  nothing extra; that is the form `goodL` needs (see `docs/lvm6/stages/X6b.md`).
-/

set_option autoImplicit false

namespace Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner LeanVM.Parameters

/-! ## `hdom` and the `K`-basis -/

/-- **`hdom` at W1's levels**: position `p` of `domE h` is `K(ptK p)`. -/
theorem domE_ptK (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) : domE h hh p = algebraMap BF64 E2 (ptK p) := rfl

/-- **The `K`-basis of `E2`** (`re`, `im`). -/
noncomputable def basisE2 : Module.Basis (Fin 2) BF64 E2 := QuadraticAlgebra.basis 1 g

/-- **X4's level descent at a deployed level** (`F = E2`, `dom = domE h`, `b = basisE2`). -/
theorem descD_correctE {m N d h : ℕ} (hh : h ≤ 64) (hN : h + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ h)
    (j : ℕ) (ch : List (E2 × E2)) (Q : Wd E2 (2 ^ h) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m)
    (hj : d + 3 + j ≤ a) (hG : GoodL d (domE h hh) j ch Q a) (hR : RepT d Tc T) (hT : DegLE d T)
    (hA : a ≤ (agree (domE h hh) T (foldsQX (domE h hh) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 N d (domE h hh) j ch Q Tc) T₀ ∧ DegLE d T₀ ∧
      a - j ≤ (agree (domE h hh) T₀ Q).card :=
  descD_correct basisE2 hN hN64 hd (domE_ptK h hh) j ch Q a Tc T hj hG hR hT hA

/-- **At the five deployed levels** (`h = ht6 i`, the decoder's table dimension `ht6 i + 1`). -/
theorem descD_correct6 (i : ℕ) {m d : ℕ} (hd : d + 1 ≤ 2 ^ ht6 i) (j : ℕ) (ch : List (E2 × E2))
    (Q : Wd E2 (2 ^ ht6 i) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m) (hj : d + 3 + j ≤ a)
    (hG : GoodL d (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q a) (hR : RepT d Tc T)
    (hT : DegLE d T)
    (hA : a ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T
      (foldsQX (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 (ht6 i + 1) d (domE (ht6 i) ((ht6_le i).trans (by norm_num)))
        j ch Q Tc) T₀ ∧ DegLE d T₀ ∧ a - j ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T₀ Q).card :=
  descD_correctE _ le_rfl (by have := ht6_le i; omega) hd j ch Q a Tc T hj hG hR hT hA

/-! ## The price of `GoodL` -/

section Price

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

/-- **`lem:fold-list` with the exceptional pairs**: `card_foldBadR_le`'s count also covers `excSet(g, f)`. -/
theorem card_foldBadR_union_le (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht'
    rcases mem_union.mp ht' with ht | ht
    swap
    · exact mem_union_left _ ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring

end Price

section Round

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)

omit [DecidableEq F] in
/-- W1's round escape is among `lem:fold-list`'s relativised pairs (the inclusion inside `card_foldEsc_le`). -/
theorem foldEsc_subset_foldBadR (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (B : Tup F (m + 1) → Prop) (u₀ w c₀ c₁ : F) :
    foldEsc dom Q W σ A d B u₀ w c₀ c₁ ⊆ foldBadR dom (fun u ↦ Q (Fin.cons false u))
      (fun u ↦ Q (Fin.cons true u)) A d (W ∘ₗ inlT) (W ∘ₗ inrT) σ u₀ w c₀ c₁ (fun p ↦ B (joinT p.1 p.2)) := by
  classical
  intro t ht
  rw [foldEsc, Finset.mem_filter] at ht
  simp only [TViol, not_forall, not_not, exists_prop] at ht
  obtain ⟨P, hP, hag, hpull, hc⟩ := ht.2
  rw [foldBadR, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, P, ?_, fun p hnear ↦ ?_, ?_⟩
  · rw [mem_tupleList]
    exact ⟨hP, hag⟩
  · exact hpull hag _ (nearT_joinT dom (P := p.1) (G := p.2) hnear)
  · rw [ClaimHolds, ← foldClaim, ← hc, foldFn_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply]

/-- **The price of `GoodL`**: from W1's invariant at `A − 1`, the round's escapes together with the exceptional
pairs that X4's `GoodL` excludes at threshold `A` are at most W1's per-round count `nAff + 2 jl n (A − 1) d |F|`
(the bound of `card_foldEsc_le`, unchanged). -/
theorem card_foldEsc_union_excSet_le (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    {A d mm D Bb : ℕ} (hgap : n * d < (A - 1) * (A - 1)) (hadm : Admissible n d A mm D Bb)
    {B : Tup F (m + 1) → Prop} (hv : TViol dom Q W σ (A - 1) d B) (u₀ w c₀ c₁ : F) :
    ((foldEsc dom Q W σ A d B u₀ w c₀ c₁ ∪
        excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℚ) ≤
      nAff (Fintype.card F) n d A mm D Bb + 2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h := card_foldBadR_union_le dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) (d := d)
    (A := A) (by rwa [hn]) (W ∘ₗ inlT) (W ∘ₗ inrT) σ (fun p ↦ B (joinT p.1 p.2))
    (fun p hp hb ↦ by
      rw [mem_pairList] at hp
      have := hv (joinT p.1 p.2) (degLE_joinT hp.1 hp.2.1) (by rw [agree_joinT]; exact hp.2.2) hb
      rwa [map_joinT] at this) u₀ w c₀ c₁
  have hmca := Lvm6.Aff.card_excSet_le_nAff dom (by rwa [hn]) (fun u ↦ Q (Fin.cons true u))
    (fun u ↦ Q (Fin.cons false u))
  rw [hn] at h hmca
  have hsub := Finset.card_le_card (Finset.union_subset_union (foldEsc_subset_foldBadR dom Q W σ A d B u₀ w c₀ c₁)
    (le_refl (excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A)))
  calc (((foldEsc dom Q W σ A d B u₀ w c₀ c₁ ∪
          excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℕ) : ℚ)
      ≤ ((excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℚ) +
          2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast hsub.trans h
    _ ≤ _ := by gcongr

end Round

end Lvm6.X

end ScopeLvm6XDescW

section ScopeSubfield32Weights
-- New for lvm6 (WP W1). The deployed verifier's weights (FORMAT6 v2.2.1 §6.6) as a `WtIface E2`:
-- a weight is `(κ, Φ)`, meaning the claim `Σ_u Σ_c Φ(u ++ c) · lowMsg_κ(U_u)(c)` on a tuple `U`
-- (leanVM `tclaim`); a fold evaluates `Φ`'s first variable at `α` (as `foldFn`); the glue adds the
-- OOD weight `λ·eq(z, ·)` and the queries' weights `λ^(k+2)·∏_i ((1 − y_i) + y_i Ŵ_i(x_k))`
-- (leanVM `eqEval`, `colFactor`/`inducedWeight`). The level's admitted weights are those with its
-- `κ` and `Φ` affine in each variable (`wokE`); with them the ladder's weight facts hold
-- (`hWH`, `hglue`, `den_wGlue`). After leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/
-- {Weights,State,Tuple}.lean` @ fdb317982.




/-!
# The deployed weights (W1)

* `bl u`: a cube point as a list of `0`/`1`; `sum_cube_succ`.
* `denE κ Φ`, **`WtE`**: the weights, `den_wFold` (folding = `foldFn`).
* `prodL a n y = ∏_{i<n} a_i(y_i)`; `MA_prodL`; `eqL z`, `colL h x`: the OOD and query weights.
* `wGlueE`: the verifier's glue at a deployed level; **`den_wGlueE`**: it means `glued (tailE2 …)`.
* `wokE κ m w`: `w.1 = κ` and `w.2` affine in each of its `m + κ` variables; `hWH_E`, `hglue_E`.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Finset

/-! ## Cube points as lists -/

/-- A cube point as a list of `0`/`1` values. -/
noncomputable def bl {n : ℕ} (u : Fin n → Bool) : List E2 := List.ofFn fun i ↦ if u i then 1 else 0

theorem bl_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bl (Fin.cons b u : Fin (n + 1) → Bool) = (if b then 1 else 0) :: bl u := by
  simp [bl, List.ofFn_succ]

theorem bl_zero (u : Fin 0 → Bool) : bl u = [] := rfl

theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : (Fin (m + 1) → Bool) → M) :
    ∑ v, f v = ∑ u, f (Fin.cons false u) + ∑ u, f (Fin.cons true u) := by
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-! ## The weights -/

/-- **A deployed weight's meaning**: `U ↦ Σ_u Σ_c Φ(u ++ c)·lowMsg_κ(U_u)(c)`. -/
noncomputable def denE {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) : Tup E2 m →ₗ[E2] E2 where
  toFun U := ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, Φ (bl u ++ bl c) * lowMsgF κ (U u) c
  map_add' U V := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a U := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The verifier's fold of a weight's table by `α`. -/
noncomputable def foldTab (Φ : List E2 → E2) (α : E2) : List E2 → E2 :=
  fun x ↦ (1 - α) * Φ (0 :: x) + α * Φ (1 :: x)

theorem denE_join {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (P G : Tup E2 m) :
    denE (m := m + 1) κ Φ (joinT P G) =
      ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, (Φ (0 :: (bl u ++ bl c)) * lowMsgF κ (P u) c +
        Φ (1 :: (bl u ++ bl c)) * lowMsgF κ (G u) c) := by
  show (∑ v : Fin (m + 1) → Bool, ∑ c : Fin κ → Bool,
    Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c) = _
  rw [sum_cube_succ (fun v ↦ ∑ c : Fin κ → Bool, Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [joinT_false, joinT_true, bl_cons, bl_cons]
  simp only [Bool.false_eq_true, if_false, if_true, List.cons_append]

theorem denE_fold {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (α : E2) :
    denE (m := m) κ (foldTab Φ α) = foldFn (denE (m := m + 1) κ Φ) α := by
  refine LinearMap.ext fun P ↦ ?_
  rw [foldFn_apply]
  have hl : (inlT P : Tup E2 (m + 1)) = joinT P 0 := rfl
  have hr : (inrT P : Tup E2 (m + 1)) = joinT 0 P := rfl
  rw [hl, hr, denE_join, denE_join]
  show (∑ u : Fin m → Bool, ∑ c : Fin κ → Bool,
    foldTab Φ α (bl u ++ bl c) * lowMsgF κ (P u) c) = _
  simp only [Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero, add_zero, zero_add, Finset.mul_sum,
    ← Finset.sum_add_distrib, foldTab]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- **The deployed weights** as the verifier holds them. -/
noncomputable def WtE : WtIface E2 where
  Wt _ := ℕ × (List E2 → E2)
  den w := denE w.1 w.2
  wFold w α := (w.1, foldTab w.2 α)
  den_wFold w α := denE_fold w.1 w.2 α

theorem wFolds_fst {m : ℕ} : ∀ (j : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    (wFolds WtE j rs w).1 = w.1
  | 0, _, _ => rfl
  | j + 1, rs, w => wFolds_fst (m := m) j rs.tail _

/-! ## Multiaffine tables -/

theorem MA_add : ∀ {n : ℕ} {f g : List E2 → E2}, MA n f → MA n g → MA n fun x ↦ f x + g x
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, hf, hg => ⟨fun X x ↦ by simp only []; rw [hf.1 X x, hg.1 X x]; ring,
      fun X ↦ MA_add (hf.2 X) (hg.2 X)⟩

theorem MA_mul_const : ∀ {n : ℕ} {f : List E2 → E2} (a : E2), MA n f → MA n fun x ↦ a * f x
  | 0, _, _, _ => trivial
  | n + 1, _, a, hf => ⟨fun X x ↦ by simp only []; rw [hf.1 X x]; ring,
      fun X ↦ MA_mul_const a (hf.2 X)⟩

theorem MA_zero : ∀ (n : ℕ), MA n fun _ : List E2 ↦ (0 : E2)
  | 0 => trivial
  | n + 1 => ⟨fun _ _ ↦ by ring, fun _ ↦ MA_zero n⟩

theorem MA_sum {ι : Type} (s : Finset ι) {n : ℕ} (f : ι → List E2 → E2)
    (hf : ∀ i ∈ s, MA n (f i)) : MA n fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MA_zero n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact MA_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem MA.fold {n : ℕ} {Φ : List E2 → E2} (h : MA (n + 1) Φ) (α : E2) : MA n (foldTab Φ α) := by
  have : foldTab Φ α = fun x ↦ Φ (α :: x) := funext fun x ↦ (h.1 α x).symm
  rw [this]
  exact h.2 α

/-- `∏_{i<n} a_i(y_i)`. -/
noncomputable def prodL (a : ℕ → E2 → E2) : ℕ → List E2 → E2
  | 0, _ => 1
  | n + 1, y => a 0 (y.headD 0) * prodL (fun i ↦ a (i + 1)) n y.tail

/-- A product of affine factors is multiaffine. -/
theorem MA_prodL : ∀ (n : ℕ) (a : ℕ → E2 → E2), (∀ i X, a i X = (1 - X) * a i 0 + X * a i 1) →
    MA n (prodL a n)
  | 0, _, _ => trivial
  | n + 1, a, ha => ⟨fun X x ↦ by simp only [prodL, List.headD_cons, List.tail_cons]; rw [ha 0 X]; ring,
      fun X ↦ by
        simp only [prodL, List.headD_cons, List.tail_cons]
        exact MA_mul_const _ (MA_prodL n _ fun i ↦ ha (i + 1))⟩

theorem bl_succ {n : ℕ} (w : Fin (n + 1) → Bool) :
    bl w = (if w 0 then 1 else 0) :: bl (fun i : Fin n ↦ w i.succ) := by
  simp [bl, List.ofFn_succ]

theorem prodL_bl : ∀ (n : ℕ) (a : ℕ → E2 → E2) (w : Fin n → Bool),
    prodL a n (bl w) = ∏ i : Fin n, a i (if w i then 1 else 0)
  | 0, _, _ => by simp [prodL]
  | n + 1, a, w => by
    rw [bl_succ, prodL, List.headD_cons, List.tail_cons, prodL_bl n _ _, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]

/-! ## The OOD and query weights -/

/-- The OOD weight `eq(z, y) = ∏_i (z_i y_i + (1 − z_i)(1 − y_i))`. -/
noncomputable def eqL {ν : ℕ} (z : Fin ν → E2) : List E2 → E2 :=
  prodL (fun i X ↦ (if h : i < ν then z ⟨i, h⟩ else 0) * X +
    (1 - if h : i < ν then z ⟨i, h⟩ else 0) * (1 - X)) ν

/-- The query weight at position `x`: `∏_{i<κ} ((1 − y_i) + y_i Ŵ_i(K(x)))`. -/
noncomputable def colL (κ : ℕ) (x : ℕ) : List E2 → E2 :=
  prodL (fun i X ↦ (1 - X) + X * algebraMap K E2 (normVanishingAt i (Lvm6.Subfield32.point x))) κ

theorem MA_eqL {ν : ℕ} (z : Fin ν → E2) : MA ν (eqL z) :=
  MA_prodL ν _ fun i X ↦ by ring

theorem MA_colL (κ x : ℕ) : MA κ (colL κ x) :=
  MA_prodL κ _ fun i X ↦ by ring

/-! ## The glue -/

theorem lowMsgF_msgPolyF {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E2) :
    lowMsgF κ (msgPolyF κ g) = g := by
  have := lowMsgF_msgPolyF_add hκ g 0
  rwa [mul_zero, add_zero] at this

/-- The current level's weight on a next tuple's polynomial reads its message. -/
theorem denE_phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64)
    (Φ : List E2 → E2) (U : Tup E2 (0 + ℓ')) :
    denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) =
      ∑ w : Fin (ko + 1) → Bool, Φ (bl w) * keyE κ' ℓ' ko hκ U w := by
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    phiE_apply, lowMsgF_msgPolyF hko]

/-- The OOD functional is the weight `eqL z` on the message. -/
theorem mleEval_eq_sum {ν : ℕ} (z : Fin ν → E2) (g : (Fin ν → Bool) → E2) :
    mleEval z g = ∑ w, g w * eqL z (bl w) := by
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [eqL, prodL_bl]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  by_cases hw : w i <;> simp [hw]

/-- A query's functional is the weight `colL` on the message. -/
theorem evx_phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64) (h : ℕ)
    (hh : h ≤ 64) (x : Fin (2 ^ h)) (U : Tup E2 (0 + ℓ')) :
    evx (domE h hh) x (phiE κ' ℓ' ko hκ U) =
      ∑ w : Fin (ko + 1) → Bool, keyE κ' ℓ' ko hκ U w * colL (ko + 1) x (bl w) := by
  simp only [evx, LinearMap.coe_mk, AddHom.coe_mk, phiE_apply, msgPolyF, eval_finsetSum,
    eval_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [colL, prodL_bl]
  show (Polynomial.map (algebraMap K E2) (novel (bitsToNat w))).eval
      (algebraMap K E2 (Lvm6.Subfield32.point x)) = _
  rw [eval_map, eval₂_at_apply, eval_novel, novelAt_bitsToNat hko, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hw : w i <;> simp [hw]

/-- The next tuples' lanes and messages as one message (`keyE`'s order). -/
def splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool) ≃ (Fin (ko + 1) → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hκ)) (Equiv.refl Bool))

theorem keyE_splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (p : (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool)) :
    keyE κ' ℓ' ko hκ U (splitE κ' ℓ' ko hκ p) = lowMsgF κ' (U p.1) p.2 := by
  obtain ⟨u, c⟩ := p
  simp [keyE, splitE, Equiv.arrowCongr_apply]

theorem splitE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (u : Fin (0 + ℓ') → Bool)
    (c : Fin κ' → Bool) (j : Fin (ko + 1)) :
    splitE κ' ℓ' ko hκ (u, c) j =
      if h : (j : ℕ) < 0 + ℓ' then u ⟨j, h⟩ else c ⟨j - (0 + ℓ'), by have := j.isLt; omega⟩ := by
  simp only [splitE, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  by_cases h : (j : ℕ) < 0 + ℓ'
  · rw [dif_pos h, show (Fin.cast hκ.symm j : Fin (0 + ℓ' + κ')) = Fin.castAdd κ' ⟨j, h⟩ from
      Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [dif_neg h, show (Fin.cast hκ.symm j : Fin (0 + ℓ' + κ')) =
      Fin.natAdd (0 + ℓ') ⟨j - (0 + ℓ'), by have := j.isLt; omega⟩ from Fin.ext (by simp; omega),
      finSumFinEquiv_symm_apply_natAdd]
    rfl

theorem bl_splitE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (p : (Fin (0 + ℓ') → Bool) × (Fin κ' → Bool)) :
    bl (splitE κ' ℓ' ko hκ p) = bl p.1 ++ bl p.2 := by
  obtain ⟨u, c⟩ := p
  refine List.ext_getElem (by simp only [bl, List.length_ofFn, List.length_append]; omega)
    fun i h1 h2 ↦ ?_
  have hlen : (bl u).length = 0 + ℓ' := by simp [bl]
  simp only [bl, List.length_ofFn] at h1
  rw [show (bl (splitE κ' ℓ' ko hκ (u, c)))[i] =
      if splitE κ' ℓ' ko hκ (u, c) ⟨i, h1⟩ then 1 else 0 by simp only [bl, List.getElem_ofFn],
    splitE_apply]
  by_cases hi : i < 0 + ℓ'
  · rw [dif_pos hi, List.getElem_append_left (by rw [hlen]; exact hi)]
    simp [bl]
  · rw [dif_neg hi, List.getElem_append_right (by rw [hlen]; omega)]
    simp only [bl, List.getElem_ofFn, List.length_ofFn]

/-- A weight on next tuples, reindexed by the one message. -/
theorem denE_eq_sum_key (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (Ψ : List E2 → E2)
    (U : Tup E2 (0 + ℓ')) :
    denE (m := 0 + ℓ') κ' Ψ U = ∑ w : Fin (ko + 1) → Bool, Ψ (bl w) * keyE κ' ℓ' ko hκ U w := by
  rw [← (splitE κ' ℓ' ko hκ).sum_comp, Fintype.sum_prod_type]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, keyE_splitE, bl_splitE]

/-- **The verifier's glue** at a deployed level: the running weight, the OOD weight, the queries'. -/
noncomputable def wGlueE (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * eqL o.z y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * colL (ko + 1) (o.ps k) y)

/-- **The glue means `glued`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueE (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut E2 ko t (2 ^ h)) :
    WtE.den (wGlueE κ' ℓ' ko t h w o) =
      glued (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE, add_mul, Finset.sum_mul]
  ring_nf

/-! ## The admitted weights -/

/-- **The weights a level admits**: its `κ`, and a table affine in each of the `m + κ` variables. -/
def wokE (κ m : ℕ) (w : WtE.Wt (0 + m)) : Prop := w.1 = κ ∧ MA (m + κ) w.2

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Weights

section ScopeSubfield32Lanes
-- New for lvm6 (WP W1). The deployed reading of a level's commitment (FORMAT6 v2.2.1 §5 "Lanes",
-- "Level-0 leaf", "Level i ≥ 1 leaf"): the word of commitment `i` as lanes (level 0: the `K` word
-- `63 − s` of the verifier's 64-word row for slot `s`; levels `≥ 1`: lane `u` is the `E2` value of
-- words `2u, 2u+1`), the fold of an opened row by the rounds (`foldRowE`, the pointwise
-- `foldsQ`), and the verifier's values `valsE`/`fvE` with the read facts the ladder asks for
-- (`MidOK.hread`, `MidOK.hstab`, `FinOK.hread`). After leanVM `Whir/Sound/State.lean`
-- (`lanesOf`, `laneO`, `foldRow_eq`) @ fdb317982.



/-!
# Lanes of a commitment (W1)

* `laneVal z row s`: lane `s` of an opened row (`z = true` at level 0).
* `wordE z i cs`: **the word of commitment `i`** of the commitments `cs`, on `m` lane variables
  (lane index `bitsToNat u`, low bit first), position `p` read at `p mod 2^ht`.
* `foldRowE x j rs L`: the lanes `L` folded by `j` rounds at the point `x`; `foldsQ_eq_foldRowE`.
* `valsE`, `fvE`: the folded row at each queried position (minus the high part at a mid level);
  `hread_valsE`, `hread_fvE`, `wordE_append`.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  Lvm6.Subfield32.Whir Finset

/-- Unpack `u32` lane `63 - s` (`< 2^32`) from `32` packed `u64` words of a level-0 leaf (`256 B` `2p` L0). -/
def lane32Bits (row : List K) (s : ℕ) : ℕ :=
  let k := 63 - s
  let w := (row.getD (k / 2) 0).toBitVec.toNat
  if k % 2 = 0 then w % 2 ^ 32 else (w / 2 ^ 32) % 2 ^ 32

theorem lane32Bits_lt (row : List K) (s : ℕ) : lane32Bits row s < 2 ^ 32 := by
  unfold lane32Bits
  dsimp only
  split_ifs <;> exact Nat.mod_lt _ (by norm_num)

/-- **Lane `s` of an opened row**: level 0 (`z = true`) unpacks packed `u32` lane `63 - s` directly into
`Subfield32.low ⊂ K ⊂ E2` via `Subfield32.point`; later levels (`z = false`) read `E2` from words `2s, 2s + 1`. -/
noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (Lvm6.Subfield32.point (lane32Bits row s))
  else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- **The word of commitment `i`**, on `m` lane variables, `2^h` positions. -/
noncomputable def wordE (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

/-- **Unconditional `Subfield32.low` membership at level 0**: every entry of `wordE true` lies in
`algebraMap K E2 '' Subfield32.low` for EVERY adversarial commitment `cs`. -/
theorem wordE_true_mem_low (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    ∃ a : K, a ∈ Lvm6.Subfield32.low ∧ wordE true i m h cs u p = algebraMap K E2 a := by
  unfold wordE
  cases cs[i]? with
  | none => exact ⟨0, Lvm6.Subfield32.low.zero_mem, by simp⟩
  | some c =>
    exact ⟨Lvm6.Subfield32.point (lane32Bits (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)),
      Lvm6.Subfield32.point_mem (lane32Bits_lt _ _), by simp [laneVal]⟩

theorem wordE_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE z i m h (cs ++ [c]) = wordE z i m h cs := by
  funext u p
  simp only [wordE, List.getElem?_append_left (by omega : i < cs.length)]

/-- **The lanes folded by `j` rounds** at the point `x`. -/
def foldRowE {m : ℕ} (x : E2) : (j : ℕ) → List (Rnd E2) → ((Fin (m + j) → Bool) → E2) →
    ((Fin m → Bool) → E2)
  | 0, _, L => L
  | j + 1, rs, L => foldRowE x j rs.tail fun u ↦
      L (Fin.cons true u) + ((rs.headD default).α + (rs.headD default).β * x) * L (Fin.cons false u)

theorem foldsQ_eq_foldRowE {n m : ℕ} (dom : Fin n ↪ E2) :
    ∀ (j : ℕ) (rs : List (Rnd E2)) (Q : Wd E2 n (m + j)) (u : Fin m → Bool) (x : Fin n),
      foldsQ dom j rs Q u x = foldRowE (dom x) j rs (fun v ↦ Q v x) u
  | 0, _, _, _, _ => rfl
  | j + 1, rs, Q, u, x => foldsQ_eq_foldRowE dom j rs.tail _ u x

/-- The row of position `k` among the opened rows. -/
def rowAt {t : ℕ} (rows : List (List K)) (k : Fin t) : List K := rows.getD k []

/-- **The verifier's values at a mid level**: each opened row folded by the rounds, minus the high
part at its point. -/
noncomputable def valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- **The verifier's values at the final level**: each opened row folded by the rounds. -/
noncomputable def fvE (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0

/-- The opened rows are the committed rows at the positions. -/
theorem rowAt_of_answer {h₀ : List Ev} {i h t : ℕ} {ps : Fin t → Fin (2 ^ h)}
    {rows : List (List K)} (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows)
    (k : Fin t) : ∃ c, (commits h₀)[i]? = some c ∧ rowAt rows k = c.2.2 ((ps k : ℕ) % 2 ^ c.1) := by
  unfold answer at hans
  cases hc : (commits h₀)[i]? with
  | none => rw [hc] at hans; exact absurd hans (by simp)
  | some c =>
    rw [hc] at hans
    simp only [Option.map_some, Option.some.injEq] at hans
    refine ⟨c, rfl, ?_⟩
    rw [rowAt, ← hans]
    simp

/-- **`MidOK.hread`** for the deployed values. -/
theorem hread_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE, hc]

/-- **`FinOK.hread`** for the deployed values. -/
theorem hread_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE, hc]

/-! ## Parameterized `nLanes`-lane Subfield32 reading for 2-level `1-SP` (`92` lanes `368 B` / `160` lanes `640 B`) -/

/-- Unpack `u32` lane `nLanes - 1 - s` (`< 2^32`) from `⌈nLanes / 2⌉` packed `u64` words of a level-0 leaf
(`0` for padded lanes `s ≥ nLanes`). Supports `nLanes = 92` (`46 u64 = 368 B` `3p` L0) and `nLanes = 160`
(`80 u64 = 640 B` `5p` `Mask160` L0). -/
def lane32BitsN (nLanes : ℕ) (row : List K) (s : ℕ) : ℕ :=
  if s < nLanes then
    let k := nLanes - 1 - s
    let w := (row.getD (k / 2) 0).toBitVec.toNat
    if k % 2 = 0 then w % 2 ^ 32 else (w / 2 ^ 32) % 2 ^ 32
  else 0

theorem lane32BitsN_lt (nLanes : ℕ) (row : List K) (s : ℕ) : lane32BitsN nLanes row s < 2 ^ 32 := by
  unfold lane32BitsN
  by_cases h : s < nLanes
  · simp only [h, ↓reduceIte]
    split_ifs <;> exact Nat.mod_lt _ (by norm_num)
  · simp [h]

/-- Generalized lane reader for 2-level WHIR: level 0 (`z = true`) unpacks `nLanes` active `u32` lanes into
`Subfield32.low ⊂ K ⊂ E2` (padded lanes `≥ nLanes` read `0`); level 1 (`z = false`) reads `E2` pairs. -/
noncomputable def laneValN (nLanes : ℕ) (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (Lvm6.Subfield32.point (lane32BitsN nLanes row s))
  else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Word of commitment `i` for parameterized active L0 lane count `nLanes`. -/
noncomputable def wordE2L (nLanes : ℕ) (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneValN nLanes z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

/-- Unconditional `Subfield32.low` membership at level 0 for any `nLanes` (`92` or `160`). -/
theorem wordE2L_true_mem_low (nLanes i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    ∃ a : K, a ∈ Lvm6.Subfield32.low ∧ wordE2L nLanes true i m h cs u p = algebraMap K E2 a := by
  unfold wordE2L
  cases cs[i]? with
  | none => exact ⟨0, Lvm6.Subfield32.low.zero_mem, by simp⟩
  | some c =>
    exact ⟨Lvm6.Subfield32.point (lane32BitsN nLanes (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)),
      Lvm6.Subfield32.point_mem (lane32BitsN_lt _ _ _), by simp [laneValN]⟩

theorem wordE2L_append (nLanes : ℕ) (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE2L nLanes z i m h (cs ++ [c]) = wordE2L nLanes z i m h cs := by
  funext u p
  simp only [wordE2L, List.getElem?_append_left (by omega : i < cs.length)]

/-- Mid-level folded values for parameterized `nLanes`. -/
noncomputable def valsE2L (nLanes : ℕ) (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneValN nLanes z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- Final-level folded values for parameterized `nLanes`. -/
noncomputable def fvE2L (nLanes : ℕ) (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneValN nLanes z (rowAt rows k) (bitsToNat v)) lane0

theorem hread_valsE2L (nLanes : ℕ) (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE2L nLanes z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE2L nLanes z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE2L, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE2L, hc]

theorem hread_fvE2L (nLanes : ℕ) (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE2L nLanes z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE2L nLanes z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE2L, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE2L, hc]

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Lanes

section ScopeSubfield32Num2
-- New for lvm6 (WP W1). The OOD, query and final-query escapes of the deployed levels are at most
-- `εI = 7·2^-131` when PARAM admits their rows (`Lvm6Params.listOK`'s `C(ℓ, 2)·(κ + k)` at the OOD
-- grind, `queryMsgOK`'s `8(A−1)^w 2^128 + 8(w+1)ℓ' n^w ≤ 7·2^g n^w` at the query grind), for the
-- `TailIface`/`FinIface` instances of `Lvm6WhirCode` at `|E2| = 2^128`.



/-!
# The deployed groups' escapes (W1)

* `adm_le`: an admitted row `8c ≤ 7·2^g` has `2^-g · c / 2^128 ≤ εI` (from `Params.group_le_εI`).
* `qry_le`: the query message's form `2^-g ((w+1)ℓ'/2^128 + ((A−1)/n)^w) ≤ εI` from `queryMsgOK`.
* **`eOod_tailE2_le`**, **`eQry_tailE2_le`**, **`eFin_finE2_le`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters
open scoped ENNReal NNReal

/-- An admitted row's escape is at most `εI = 25·2^-133`. -/
theorem adm_le {c g : ℕ} (h : Lvm6.Params.admits c g = true) :
    (2 : ℝ≥0∞)⁻¹ ^ g * (c : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have hn := Lvm6.Params.group_le_εI h
  have hc : ((((c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) : ℝ≥0)) : ℝ≥0∞) ≤
      (((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0)) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  rw [div_eq_mul_inv, show ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 by norm_num, ENNReal.inv_pow, pow_add]
  ring

set_option maxRecDepth 4000 in
/-- **The query message's escape** from PARAM's integer form (`B = A − 1`). -/
theorem qry_le {n w ℓ' B g : ℕ} (hn : 0 < n)
    (h : 32 * B ^ w * 2 ^ 128 + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((((w + 1) * ℓ' : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  set a : ℕ := (w + 1) * ℓ'
  have hcast : (32 : ℝ) * (B : ℝ) ^ w * (2 : ℝ) ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w ≤
      25 * (2 : ℝ) ^ g * (n : ℝ) ^ w := by
    have : ((32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w : ℕ) : ℝ) ≤ ((25 * 2 ^ g * n ^ w : ℕ) : ℝ) := by
      exact_mod_cast (show 32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w ≤ 25 * 2 ^ g * n ^ w by
        simpa [a, mul_assoc] using h)
    push_cast at this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hnR w
  have hQ : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hP : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have key : (2 : ℝ)⁻¹ ^ g * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ 25 * (2 : ℝ)⁻¹ ^ 133 := by
    rw [div_pow, div_add_div _ _ hQ.ne' hN.ne', inv_pow, inv_pow, ← div_eq_inv_mul,
      div_div, div_le_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 133 = 32 * 2 ^ 128 := by norm_num
    rw [e]
    have hmul := mul_le_mul_of_nonneg_right hcast hQ.le
    calc (a : ℝ) * (n : ℝ) ^ w + 2 ^ 128 * (B : ℝ) ^ w
        = ((32 * (B : ℝ) ^ w * 2 ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w) * 2 ^ 128) /
            (32 * 2 ^ 128) := by field_simp; ring
      _ ≤ (25 * (2 : ℝ) ^ g * (n : ℝ) ^ w * 2 ^ 128) / (32 * 2 ^ 128) := by gcongr
      _ = 25 * (32 * 2 ^ 128)⁻¹ * (2 ^ 128 * (n : ℝ) ^ w * 2 ^ g) := by field_simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : (2 : ℝ≥0∞)⁻¹ ^ g * (((a : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

/-- **The OOD group's escape** at a deployed level, from PARAM's admitted row `C(L', 2)·(ko + 1)`. -/
theorem eOod_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst : ℕ)
    (hadm : Lvm6.Params.admits (Lst.choose 2 * (ko + 1)) g = true) :
    eOod (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eOod
  rw [card_E2]
  exact adm_le hadm

/-- **The query message's escape** at a deployed level, from PARAM's `queryMsgOK` form. -/
theorem eQry_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * Lst * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eQry (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst A ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eQry
  rw [card_E2]
  exact qry_le (by positivity) hq

/-- **The final position group's escape**, from PARAM's `queryMsgOK` form with no next list. -/
theorem eFin_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eFin (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) g A ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have := qry_le (n := 2 ^ h) (by positivity) hq
  simp only [mul_zero, Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Num2
