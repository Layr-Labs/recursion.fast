import Lvm6KPack
import LvmWhirPathR
import PackedBundle0102
import PackedBundle0156Part1

section BroadPackedBundle0160

section ScopeLvm6WhirE2
-- New for lvm6 (WP W1). The deployed challenge field `E2` with F1's group rule (`Lvm6FSGroup`:
-- `grp6`, `doomGrp6`, `doomSep6`, `grpEsc_eq_card`) as a `ChalIface`: the group is `grp6 g k`
-- (nonce, ground draw with `require (powOK g c₀)`, `k` draws; values `e2OfE`, lanes 0–1), the bind
-- is season 1's `e2Sep`. The invariant of the commitments becomes doom over a two-point candidate
-- map (`cmap`), one per start commitment list (`Spec.exPre`). The count is season 1's grind fact
-- `LvmE2Grind.card_powOK_prod` (`pwE2`, through `pwCount_le`).

/-!
# `E2` as the challenge field (`ChalIface E2`)

* `pwE2`: answers `c : E` with value `e2OfE c`, work `powOK g c`, `2^64` answers per value,
  `gmax = 64`, `card_pw` from `card_powOK_prod`.
* `grpEsc_le_grpE`: F1's joint escape of a group is at most `grpE E2 g k P = 2^-g |P| / |E2|^(k+1)`.
* `cmap cs₀`: the candidate `true` while the commitments are `cs₀`, else `false` (stable, one point).
* **`chalE2`**: `grp := grp6`, `sep := e2Sep`; `grpSpec` from `doomGrp6`, `sepSpec` from `doomSep6`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open scoped ENNReal

theorem powOK_zero (c : E) : Verifier.powOK 0 c := by
  unfold Verifier.powOK
  rw [← eNatEquiv_val]
  exact lt_of_lt_of_le (eNatEquiv c).isLt (by norm_num)

/-- **Answers of `E` with their `E2` values and proof of work.** -/
noncomputable def pwE2 : PwIface E2 where
  dec := e2OfE
  pw := Verifier.powOK
  pwDec := fun g c ↦ Verifier.instDecidablePowOK g c
  m := 2 ^ 64
  card_E := by rw [card_E, card_E2, ← pow_add]
  fiber := fun y ↦ by
    have h := card_powOK_prod (g := 0) (by norm_num) (fun x ↦ x = y)
    rw [show (univ.filter fun x : E2 ↦ x = y) = {y} from by ext; simp, Finset.card_singleton,
      one_mul, Nat.sub_zero] at h
    rw [← h]
    exact congrArg Finset.card (Finset.filter_congr fun c _ ↦ by simp [powOK_zero c])
  gmax := 64
  card_pw := fun g hg P ↦ by
    have h := card_powOK_prod hg (fun x ↦ x ∈ P)
    rw [show (univ.filter fun x : E2 ↦ x ∈ P) = P from by ext; simp] at h
    have h2 : (2 : ℝ≥0∞) ^ (64 - g) = (2 : ℝ≥0∞)⁻¹ ^ g * 2 ^ 64 := by
      rw [show (2 : ℝ≥0∞) ^ 64 = 2 ^ g * 2 ^ (64 - g) by rw [← pow_add, Nat.add_sub_cancel' hg],
        ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    calc _ = ((P.card * 2 ^ (64 - g) : ℕ) : ℝ≥0∞) := by
          rw [← h]
      _ = (2 : ℝ≥0∞)⁻¹ ^ g * (((2 ^ 64 : ℕ) : ℝ≥0∞) * P.card) := by
          push_cast; rw [h2]; ring
      _ ≤ _ := le_rfl

theorem gv_ofFn {k : ℕ} (f : Fin k → E2) : gv (List.ofFn f) = f := by
  funext i
  simp [gv, List.getD_eq_getElem?_getD]

open Classical in
/-- **F1's joint escape is the count `grpE`**: `grpEsc g k (P ∘ gv) ≤ 2^-g |P| / |E2|^(k+1)`. -/
theorem grpEsc_le_grpE {g : ℕ} (hg : g ≤ 64) (k : ℕ) (P : (Fin (k + 1) → E2) → Prop) :
    grpEsc g k (fun ys ↦ P (gv ys)) ≤ grpE E2 g k P := by
  rw [grpEsc_eq_card, ENNReal.inv_pow, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_))
    zero_le') (pwCount_le pwE2 hg k (univ.filter P))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, gv_ofFn] at hw ⊢
  exact hw

/-! ## The two-point candidate map -/

theorem commits_app (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

open Classical in
/-- The candidate `true` while the commitments are `cs₀`, else `false`. -/
noncomputable def cmap (cs₀ : List (ℕ × ℕ × Word)) (h : List Ev) : Set Bool :=
  if commits h = cs₀ then {true} else {false}

theorem cmap_stable (cs₀ : List (ℕ × ℕ × Word)) : Stable (cmap cs₀) := fun h₀ l hl ↦ by
  unfold cmap
  rw [commits_app, hl, List.append_nil]

theorem cmap_card (cs₀ : List (ℕ × ℕ × Word)) (h : List Ev) : (cmap cs₀ h).ncard ≤ 1 := by
  unfold cmap
  split_ifs <;> simp

/-- The predicate of `cmap`'s candidates: `P` at `true`, nothing at `false`. -/
def onTrue (P : Prop) : Bool → Prop
  | true => P
  | false => True

theorem doomed_onTrue {cs₀ : List (ℕ × ℕ × Word)} {P : Prop} {h : List Ev} :
    Doomed (cmap cs₀) (onTrue P) h ↔ commits h = cs₀ ∧ ¬ P := by
  unfold Doomed cmap
  by_cases hc : commits h = cs₀ <;> simp [hc, onTrue]

/-! ## The deployed challenge field -/

/-- **The deployed challenge field**: F1's group `grp6` and bind `e2Sep` with their doom rules. -/
noncomputable def chalE2 : ChalIface E2 where
  rd := e2OfE
  grp := grp6
  sep := e2Sep
  gmax := 64
  grpSpec g k hg Inv Good e he hesc :=
    (Spec.exPre (Pre := fun cs₀ h ↦ Doomed (cmap cs₀) (onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
      (doomGrp6 (εmax := e) (T := 0) (cmap_stable cs₀) (cmap_card cs₀) (onTrue (¬ Inv cs₀))
        (fun ys ↦ onTrue (¬ Good (gv ys) cs₀)) e (fun q hq ↦ by
          cases q with
          | false => exact absurd trivial hq
          | true =>
            exact (grpEsc_le_grpE hg k (fun u ↦ ¬ Good u cs₀)).trans
              (hesc cs₀ (not_not.mp hq))) he (by simp)).mono (fun _ h ↦ h)
        (fun ys h hp ↦ by
          obtain ⟨hc, hG⟩ := doomed_onTrue.mp hp.2
          rw [hc]
          exact not_not.mp hG) le_rfl le_rfl le_rfl).mono
      (fun h hI ↦ ⟨commits h, doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
  sepSpec Inv εmax T :=
    (Spec.exPre (Pre := fun cs₀ h ↦ Doomed (cmap cs₀) (onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
      (doomSep6 (εmax := εmax) (T := T) (cmap_stable cs₀) (cmap_card cs₀)
        (onTrue (¬ Inv cs₀))).mono (fun _ h ↦ h)
        (fun _ h hp ↦ by
          obtain ⟨hc, hI⟩ := doomed_onTrue.mp hp
          rw [hc]
          exact not_not.mp hI) le_rfl le_rfl le_rfl).mono
      (fun h hI ↦ ⟨commits h, doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl

end Lvm6.Whir

end ScopeLvm6WhirE2
end BroadPackedBundle0160

section BroadPackedBundle0171Part1

section ScopeLvm6WhirPos
-- New for lvm6 (WP W1). The deployed query positions (FORMAT6 v2.2.1 §5 "Positions"): a draw's
-- value `N = c₀ + 2^64·c₁` (lanes 0–1) gives the positions `(N >> (j·ht)) mod 2^ht`,
-- `j < ⌊128/ht⌋`; a level's `t` positions are the first `t` of its draws' positions. Their count
-- `card_posE2` is `TailIface.card_pos`/`FinIface.card_pos`: all positions in `S` with probability at
-- most `(|S|/2^ht)^t`. After leanVM `Whir/Sound/Queries.lean` (`card_chunks`) @ fdb317982 and
-- season 1's `LvmWhirGroupEscape.eNatEquiv`, here for the `E2` values of several draws.

/-!
# The deployed positions (W1)

* `e2Nat y = re + 2^64·im` (the draw's lanes 0–1 as a number); `e2NatEquiv : E2 ≃ [0, 2^128)`.
* `posE2 h c d t v k`: position `k` is digit `k mod c` (base `2^h`) of draw `k / c`'s number.
* `card_digits`: among `d`-tuples of numbers below `R·B^c`, exactly `|S|^t B^(dc−t) R^d` have their
  first `t` digits (draw-major, `c` per draw) in `S`.
* **`card_posE2`**: `#{v | ∀ k, posE2 v k ∈ S} ≤ |E2|^d (|S|/2^h)^t` for `c·h ≤ 128`, `t ≤ d·c`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier Finset
open scoped ENNReal

/-! ## `E2` values as numbers -/

/-- A draw's value as a number: lane 0 plus `2^64` times lane 1. -/
def e2Nat (y : E2) : ℕ := kToNat y.re + 2 ^ 64 * kToNat y.im

/-- The two lanes of a value as `64`-bit digits. -/
def e2Digits (y : E2) : Fin 2 → Fin (2 ^ 64) := ![y.re.toBitVec.toFin, y.im.toBitVec.toFin]

theorem e2Digits_injective : Function.Injective e2Digits := by
  intro y y' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [e2Digits, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact QuadraticAlgebra.ext (BF64.toBitVec_injective (BitVec.toFin_inj.mp h0))
    (BF64.toBitVec_injective (BitVec.toFin_inj.mp h1))

/-- **The value as a number is a bijection `E2 ≃ [0, 2^128)`.** -/
noncomputable def e2NatEquiv : E2 ≃ Fin ((2 ^ 64) ^ 2) :=
  Equiv.ofBijective (fun y ↦ finFunctionFinEquiv (e2Digits y))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨finFunctionFinEquiv.injective.comp e2Digits_injective, by
        rw [card_E2, Fintype.card_fin, ← pow_mul]⟩)

theorem e2NatEquiv_val (y : E2) : (e2NatEquiv y : ℕ) = e2Nat y := by
  show (finFunctionFinEquiv (e2Digits y) : ℕ) = _
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_two]
  simp only [e2Nat, kToNat, e2Digits, Matrix.cons_val_zero, Matrix.cons_val_one,
    BitVec.val_toFin, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [Nat.mul_comm]

/-! ## Digits -/

/-- The digit `x / B^j mod B` of a number below `R·B^c`, as `Fin B`. -/
def digF {B : ℕ} (hB : 0 < B) (x j : ℕ) : Fin B := ⟨x / B ^ j % B, Nat.mod_lt _ hB⟩

/-- Below `c` digits, reducing mod `B^c` keeps the digit. -/
theorem div_pow_mod_of_lt {B c j : ℕ} (hB : 0 < B) (hj : j < c) (x : ℕ) :
    x % B ^ c / B ^ j % B = x / B ^ j % B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show B ^ (j + m + 1) = B ^ j * B ^ (m + 1) by rw [← pow_add]; ring_nf,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))]

/-- The digits of `d` numbers, draw-major: an equivalence with the digits and the high parts. -/
noncomputable def digEquiv (B c R d : ℕ) :
    (Fin d → Fin (R * B ^ c)) ≃ (Fin (d * c) → Fin B) × (Fin d → Fin R) :=
  (Equiv.piCongrRight fun _ ↦ finProdFinEquiv.symm).trans <|
    (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
      (Equiv.prodComm _ _).trans <|
        Equiv.prodCongr ((Equiv.piCongrRight fun _ ↦ finFunctionFinEquiv.symm).trans <|
          (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))) (Equiv.refl _)

theorem digEquiv_fst {B c R d : ℕ} (hB : 0 < B) (v : Fin d → Fin (R * B ^ c)) (k : Fin (d * c)) :
    (digEquiv B c R d v).1 k = digF hB (v (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := by
  have hc : (finProdFinEquiv.symm k).2.val < c := (finProdFinEquiv.symm k).2.isLt
  simp only [digEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_apply,
    Prod.swap, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Equiv.piCongrRight_apply,
    Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, Equiv.curry_symm_apply,
    Function.uncurry]
  ext
  simp only [finFunctionFinEquiv_symm_apply_val, digF, finProdFinEquiv_symm_apply, Fin.modNat,
    Fin.val_mk]
  exact div_pow_mod_of_lt hB hc _

open Classical in
/-- **The digit count**: `|S|^t · B^(dc − t) · R^d` tuples have their first `t` digits in `S`. -/
theorem card_digits {B c R d t : ℕ} (hB : 0 < B) (ht : t ≤ d * c) (S : Finset (Fin B)) :
    (univ.filter fun v : Fin d → Fin (R * B ^ c) ↦ ∀ k : Fin (d * c), (k : ℕ) < t →
      (digEquiv B c R d v).1 k ∈ S).card = S.card ^ t * B ^ (d * c - t) * R ^ d := by
  rw [← Finset.card_map (digEquiv B c R d).toEmbedding]
  have : (univ.filter fun v : Fin d → Fin (R * B ^ c) ↦ ∀ k : Fin (d * c), (k : ℕ) < t →
      (digEquiv B c R d v).1 k ∈ S).map (digEquiv B c R d).toEmbedding =
      Fintype.piFinset (fun k : Fin (d * c) ↦ if (k : ℕ) < t then S else univ) ×ˢ univ := by
    ext ⟨H, r⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, Fintype.mem_piFinset, Equiv.apply_symm_apply]
    refine forall_congr' fun k ↦ ?_
    split_ifs with hk <;> simp [hk]
  rw [this, Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  simp only [apply_ite Finset.card, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (univ.filter fun k : Fin (d * c) ↦ (k : ℕ) < t).card = t := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 : (univ.filter fun k : Fin (d * c) ↦ ¬ (k : ℕ) < t).card = d * c - t := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (d * c))))
      (fun k : Fin (d * c) ↦ (k : ℕ) < t)
    rw [Finset.card_univ, Fintype.card_fin, h1] at this
    omega
  rw [h1, h2]

/-! ## The deployed positions -/

/-- **The positions of a level** (FORMAT6 §5): position `k` is digit `k mod c` (base `2^h`) of the
number of draw `k / c`, `c = ⌊128/h⌋` positions per draw. -/
def posE2 (h c d t : ℕ) (hc : 0 < c) (ht : t ≤ d * c) (v : Fin d → E2) (k : Fin t) :
    Fin (2 ^ h) :=
  ⟨e2Nat (v ⟨k / c, (Nat.div_lt_iff_lt_mul hc).mpr (by have := k.isLt; omega)⟩) / (2 ^ h) ^ (k % c)
    % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

open Classical in
/-- **The positions' count**: all `t` positions fall in `S` for at most `|E2|^d (|S|/2^h)^t` of the
draws' values, when `c·h ≤ 128` and `t ≤ d·c`. -/
theorem card_posE2 {h c d t : ℕ} (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ d * c)
    (S : Finset (Fin (2 ^ h))) :
    ((univ.filter fun v : Fin d → E2 ↦ ∀ k, posE2 h c d t hc ht v k ∈ S).card : ℝ≥0∞) ≤
      (Fintype.card E2 : ℝ≥0∞) ^ d * ((S.card : ℝ≥0∞) / (2 ^ h : ℕ)) ^ t := by
  have hB : 0 < 2 ^ h := by positivity
  have hRB : (2 ^ 64) ^ 2 = 2 ^ (128 - c * h) * (2 ^ h) ^ c := by
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm h c]
    congr 1; omega
  let eqv : E2 ≃ Fin (2 ^ (128 - c * h) * (2 ^ h) ^ c) := e2NatEquiv.trans (finCongr hRB)
  have hv : ∀ y, (eqv y : ℕ) = e2Nat y := fun y ↦ by
    rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, e2NatEquiv_val]
  -- transport to numbers
  have hmap : (univ.filter fun v : Fin d → E2 ↦ ∀ k, posE2 h c d t hc ht v k ∈ S).map
      (Equiv.piCongrRight fun _ ↦ eqv).toEmbedding ⊆
      univ.filter fun w : Fin d → Fin (2 ^ (128 - c * h) * (2 ^ h) ^ c) ↦
        ∀ k : Fin (d * c), (k : ℕ) < t → (digEquiv (2 ^ h) c (2 ^ (128 - c * h)) d w).1 k ∈ S := by
    intro w hw
    rw [Finset.mem_map_equiv, Finset.mem_filter] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk
    have hkp := hw.2 ⟨k, hk⟩
    rw [digEquiv_fst hB]
    convert hkp using 1
    simp only [posE2, digF, Equiv.piCongrRight_symm_apply, finProdFinEquiv_symm_apply,
      Fin.divNat, Fin.modNat]
    congr 2
    rw [← hv, Pi.map_apply, Equiv.apply_symm_apply]
  have hcard := (Finset.card_le_card hmap).trans_eq
    (card_digits (R := 2 ^ (128 - c * h)) hB ht S)
  rw [Finset.card_map] at hcard
  have hB0 : ((2 ^ h : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hBt : ((2 ^ h : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
  have hsplit : ((2 ^ h : ℕ) : ℝ≥0∞) ^ (c * d) =
      ((2 ^ h : ℕ) : ℝ≥0∞) ^ (d * c - t) * ((2 ^ h : ℕ) : ℝ≥0∞) ^ t := by
    rw [← pow_add, mul_comm c d, Nat.sub_add_cancel ht]
  have hinv : ((2 ^ h : ℕ) : ℝ≥0∞) ^ t * (((2 ^ h : ℕ) : ℝ≥0∞)⁻¹) ^ t = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hB0 hBt, one_pow]
  have hE : (Fintype.card E2 : ℝ≥0∞) = ((2 ^ (128 - c * h) : ℕ) : ℝ≥0∞) * ((2 ^ h : ℕ) : ℝ≥0∞) ^ c := by
    rw [card_E2, show (2 ^ 128 : ℕ) = 2 ^ (128 - c * h) * (2 ^ h) ^ c by rw [← hRB]; norm_num]
    push_cast; ring
  calc ((univ.filter fun v : Fin d → E2 ↦ ∀ k, posE2 h c d t hc ht v k ∈ S).card : ℝ≥0∞)
      ≤ ((S.card ^ t * (2 ^ h) ^ (d * c - t) * (2 ^ (128 - c * h)) ^ d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcard
    _ = (S.card : ℝ≥0∞) ^ t * ((2 ^ h : ℕ) : ℝ≥0∞) ^ (d * c - t) *
          ((2 ^ (128 - c * h) : ℕ) : ℝ≥0∞) ^ d *
          (((2 ^ h : ℕ) : ℝ≥0∞) ^ t * (((2 ^ h : ℕ) : ℝ≥0∞)⁻¹) ^ t) := by
        rw [hinv, mul_one]; push_cast; ring
    _ = (((2 ^ (128 - c * h) : ℕ) : ℝ≥0∞) * ((2 ^ h : ℕ) : ℝ≥0∞) ^ c) ^ d *
          ((S.card : ℝ≥0∞) * ((2 ^ h : ℕ) : ℝ≥0∞)⁻¹) ^ t := by
        rw [mul_pow, mul_pow, ← pow_mul, hsplit]; ring
    _ = (Fintype.card E2 : ℝ≥0∞) ^ d * ((S.card : ℝ≥0∞) / ((2 ^ h : ℕ) : ℝ≥0∞)) ^ t := by
        rw [hE, div_eq_mul_inv]

end Lvm6.Whir

end ScopeLvm6WhirPos

section ScopeLvm6FSGroupT
-- New for L13 (B_FRAC, `fs6::params::B_FRAC`): a ground group whose proof of work is `lane < T` for an
-- integer threshold `T` (the prover's `fs6::codec::pow_ok_t`, refv `VChain::ground_t`), not `lane < 2^(64−g)`.
-- The group rule `Lvm6FSGroup` proves for `powOK g` is proved here once for any decidable proof-of-work predicate
-- on the ground draw (`draws6P`, `doomGrp6P`); `powOK g` (bits) and `powOKT T` (threshold) are its instances, and
-- the threshold group at `T = 2^(64−g)` is the bits group (`grp6T_two_pow`).

/-!
# Ground groups at a threshold

* **`powOKT T c`**: the ground draw's PoW lane (limb 2) is `< T`; `powOKT_two_pow`: at `T = 2^(64−g)` it is `powOK g`.
  **`powOK6T T a`**: the same on the oracle's answer bytes (lane 2, bytes 16–23); `powOK6T_iff`; `powOK6T_two_pow`;
  the control `ans0_powT` (the answer `00 … 1f` passes at its lane `+ 1`, fails at its lane).
* `card_kToNat_ltT`, **`card_powOKT_prod`**: `#{c : E | powOKT T c ∧ e2OfE c ∈ P} = |P|·T` for `T ≤ 2^64`.
* `draws6P pw k`, `grp6P pw k`, `grpEscP`, `escRet_draws6P`, `doomDraws6P`, **`doomGrp6P`**: `Lvm6FSGroup`'s draws,
  escape and doom rule for a proof-of-work predicate `pw` on the ground draw. `draws6_eq_P`: `draws6 g k` is
  `draws6P (powOK g) k`.
* **`grp6T T k`** (`grp6P (powOKT T) k`), `grp6T_two_pow`, `grpEscT_eq_card`, **`grpEscT_le`**: the escape of a
  threshold group for bad values `P ⊆ E2^(k+1)` is at most `grpET T k P = T/2^64 · |P| / |E2|^(k+1)`.
* **`grp6TSpec`**: the group rule at a threshold, in `ChalIface.grpSpec`'s form (from an invariant of the
  commitments to good values, escape `e` whenever `grpET` of the bad values is at most `e`, lead `0`).
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open scoped ENNReal

/-! ## The threshold test -/

/-- **The proof of work at threshold `T`** on a ground draw `c : E`: its PoW lane (limb 2) is `< T`. -/
def powOKT (T : ℕ) (c : E) : Prop := kToNat (c.limb 2) < T

instance (T : ℕ) : DecidablePred (powOKT T) := fun c ↦ inferInstanceAs (Decidable (kToNat (c.limb 2) < T))

/-- **At `T = 2^(64−g)` the threshold test is the `g`-bit test** (`g ≤ 64`). -/
theorem powOKT_two_pow {g : ℕ} (hg : g ≤ 64) (c : E) : powOKT (2 ^ (64 - g)) c ↔ powOK g c :=
  (powOK_iff_lane2 hg c).symm

/-- **The threshold test on the answer bytes**: lane 2 (bytes 16–23) is `< T` (refv `pow_ok_t`). -/
def powOK6T (T : ℕ) (a : RecursionFast.Digest) : Bool := decide ((powLane a).toNat < T)

/-- `powOK6T` is `powOKT` on the scheme's challenge `chalOf a`. -/
theorem powOK6T_iff (T : ℕ) (a : RecursionFast.Digest) : powOK6T T a = true ↔ powOKT T (Lvm.FS.chalOf a) := by
  rw [powOK6T, decide_eq_true_iff, powOKT, ← lane2_chalOf]
  rfl

/-! ## The count -/

/-- `T` words of `K` lie below `T ≤ 2^64`. -/
theorem card_kToNat_ltT {T : ℕ} (hT : T ≤ 2 ^ 64) : (univ.filter fun a : K ↦ kToNat a < T).card = T := by
  have h1 : (univ.filter fun a : K ↦ kToNat a < T).card =
      (univ.filter fun x : Fin (2 ^ 64) ↦ (x : ℕ) < T).card := by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, Fin.card_filter_val_lt]
  exact min_eq_right hT

/-- **The accepted answers whose `E2` challenge lies in `P`** at threshold `T ≤ 2^64` are `|P|·T`: the product set
`P × [0, T)` under `E ≃ E2 × K`. -/
theorem card_powOKT_prod {T : ℕ} (hT : T ≤ 2 ^ 64) (P : E2 → Prop) [DecidablePred P] :
    (univ.filter fun c : E ↦ powOKT T c ∧ P (e2OfE c)).card = (univ.filter P).card * T := by
  have e : (univ.filter P).card * T = ((univ.filter P) ×ˢ (univ.filter fun a : K ↦ kToNat a < T)).card := by
    rw [Finset.card_product, card_kToNat_ltT hT]
  rw [e, ← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y, a⟩
  rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
  have hs := eSplit.apply_symm_apply (y, a)
  have h1 : e2OfE (eSplit.symm (y, a)) = y := congrArg Prod.fst hs
  have h2 : (eSplit.symm (y, a)).limb 2 = a := congrArg Prod.snd hs
  simp only [Finset.mem_univ, true_and, powOKT, h1, h2]
  exact and_comm

/-! ## The draws of a group for a proof-of-work predicate -/

section P

variable (pw : E → Prop) [DecidablePred pw]

/-- **The draws of a group**: the ground draw, rejected unless `pw` holds of it, then `k` further draws. -/
def draws6P (k : ℕ) : VerifierProgram (List E2) :=
  .sample fun c ↦ if pw c then drawN k (fun cs ↦ .ret (e2OfE c :: cs.map e2OfE)) else .fail

/-- **A ground group** for `pw`: the nonce, then the draws. -/
def grp6P (k : ℕ) : VerifierProgram (List E2) := VerifierProgram.readScalar >>= fun _ ↦ draws6P pw k

theorem grp6_eq_P (g k : ℕ) : grp6 g k = grp6P (powOK g) k := rfl

open VerifierProgram in
theorem noMove_draws6P (k : ℕ) : NoMove (draws6P pw k) := fun c ↦ by
  by_cases h : pw c
  · simp only [h, ite_true]; exact noMove_drawN (f := fun cs ↦ .ret (e2OfE c :: cs.map e2OfE))
      (fun _ ↦ trivial) k
  · simp only [h, ite_false]; trivial

/-- **The escape of a group** for the event `P` on its values: `pw` holds of the ground draw and `P` holds, jointly
over the `k + 1` draws. -/
noncomputable def grpEscP (k : ℕ) (P : List E2 → Prop) : ℝ≥0∞ :=
  avgE fun c ↦ if pw c then avgN k (fun cs ↦ indE (P (e2OfE c :: cs.map e2OfE))) else 0

open Classical in
/-- The escape as a count over the `k + 1` draws. -/
theorem grpEscP_eq_card (k : ℕ) (P : List E2 → Prop) :
    grpEscP pw k P = ((univ.filter fun w : Fin (k + 1) → E ↦
      pw (w 0) ∧ P (List.ofFn fun i ↦ e2OfE (w i))).card : ℝ≥0∞) *
      ((Fintype.card E : ℝ≥0∞) ^ (k + 1))⁻¹ := by
  rw [Finset.card_filter, Nat.cast_sum, ← (Fin.consEquiv fun _ : Fin (k + 1) ↦ E).sum_comp,
    Fintype.sum_prod_type, pow_succ', ENNReal.mul_inv
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (Or.inl (ENNReal.natCast_ne_top _)),
    grpEscP, avgE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [avgN_eq_sum, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, List.ofFn_succ,
    Fin.cons_succ, List.map_ofFn, Function.comp_def]
  split_ifs with hw
  · simp only [hw, true_and, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hP : P (e2OfE c :: List.ofFn fun i ↦ e2OfE (v i)) <;> simp [indE, hP]
  · simp [hw]

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T₀ : ℝ≥0∞}

open Classical in
/-- The escape of the draws from `Doomed C A`: `L₀` times the per-candidate joint escape. -/
theorem escRet_draws6P (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {k : ℕ} (A : β → Prop)
    (A' : List E2 → β → Prop) (e : ℝ≥0∞) (hesc : ∀ q, ¬ A q → grpEscP pw k (fun ys ↦ A' ys q) ≤ e)
    (h₀ : List Ev) (hd : Doomed C A h₀) :
    LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6P pw k) ≤ L₀ * e := by
  have hfin : (C h₀).Finite := Set.toFinite _
  set S := hfin.toFinset
  have hS : (S.card : ℝ≥0∞) ≤ L₀ := by
    have := hcard h₀
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  have hpt : ∀ (c : E) (cs : List E), cs.length = k →
      (if (e2OfE c :: cs.map e2OfE).length = k + 1 ∧
          Doomed C (A' (e2OfE c :: cs.map e2OfE)) (h₀ ++ ([] ++ [Ev.sample c] ++ cs.map Ev.sample))
        then (0 : ℝ≥0∞) else 1) ≤ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q) := by
    intro c cs hcs
    split_ifs with hp
    · exact zero_le
    · have hl : (e2OfE c :: cs.map e2OfE).length = k + 1 := by simp [hcs]
      have hcm : commits ([] ++ [Ev.sample c] ++ cs.map Ev.sample) = [] := by
        simpa [commits] using commits_map_sample cs
      rw [Doomed.append hst hcm] at hp
      have : ¬ Doomed C (A' (e2OfE c :: cs.map e2OfE)) h₀ := fun h ↦ hp ⟨hl, h⟩
      simp only [Doomed, not_forall, not_not] at this
      obtain ⟨q, hq, ha⟩ := this
      have hqS : q ∈ S := hfin.mem_toFinset.mpr hq
      calc (1 : ℝ≥0∞) = indE (A' (e2OfE c :: cs.map e2OfE) q) := by simp [indE, ha]
        _ ≤ _ := Finset.single_le_sum (f := fun q ↦ indE (A' (e2OfE c :: cs.map e2OfE) q))
            (fun _ _ ↦ zero_le) hqS
  have hstep : LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6P pw k) ≤
      avgE fun c ↦ if pw c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0 := by
    simp only [LeanVM.Protocol.Compile.VerifierProgram.escRet, draws6P,
      LeanVM.Protocol.Compile.VerifierProgram.retExp, avgE]
    gcongr with c
    split_ifs with hw
    · rw [retExp_drawN]
      refine avgN_mono fun cs hcs ↦ ?_
      simp only [LeanVM.Protocol.Compile.VerifierProgram.retExp]
      convert hpt c cs hcs
    · simp [LeanVM.Protocol.Compile.VerifierProgram.retExp]
  refine hstep.trans ?_
  have hsum : (avgE fun c ↦ if pw c then
      avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
      ∑ q ∈ S, grpEscP pw k (fun ys ↦ A' ys q) := by
    have hfun : (fun c ↦ if pw c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
        fun c ↦ ∑ q ∈ S, (if pw c then
          avgN k (fun cs ↦ indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) := by
      funext c; split_ifs <;> simp [avgN_finsetSum]
    rw [hfun, avgE_finsetSum]
    rfl
  rw [hsum]
  calc ∑ q ∈ S, grpEscP pw k (fun ys ↦ A' ys q) ≤ ∑ _q ∈ S, e :=
        Finset.sum_le_sum fun q hq ↦ hesc q (hd q (hfin.mem_toFinset.mp hq))
    _ = S.card * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * e := by gcongr

/-- The draws' specification (`Spec.ofNoMove`). -/
noncomputable def doomDraws6P (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEscP pw k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T₀ ≤ εmax) :
    Spec (draws6P pw k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax
      (L₀ * e + T₀) T₀ :=
  Spec.ofNoMove (fun _ ha ↦ VerifierProgram.NoMove.not_isMove
      (VerifierProgram.NoMove.after (noMove_draws6P pw k) ha))
    ((le_self_add.trans he).trans_lt hε)
    (fun h₀ hd ↦ escRet_draws6P pw hst hcard A A' e hesc h₀ hd)

/-- **The doom rule of a ground group for `pw`**: from doom of `A` to doom of `A' ys` at the group's values `ys`,
when each candidate not alive becomes alive with joint probability `≤ e` (`grpEscP`). Lead `0` (the nonce is a
move); the group is `L₀ · e + T₀ ≤ εmax`. -/
noncomputable def doomGrp6P (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEscP pw k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T₀ ≤ εmax) :
    Spec (grp6P pw k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax 0 T₀ :=
  (doomRead hst A he).bind' fun _ ↦ doomDraws6P pw hst hcard A A' e hesc hε he

end Doom

end P

/-! ## The threshold group -/

/-- **A ground group at threshold `T`** (B_FRAC): the nonce, the ground draw with `lane < T`, `k` further draws. -/
def grp6T (T k : ℕ) : VerifierProgram (List E2) := grp6P (powOKT T) k

/-- **At `T = 2^(64−g)` the threshold group is the `g`-bit group** `grp6 g k`. -/
theorem grp6T_two_pow {g : ℕ} (hg : g ≤ 64) (k : ℕ) : grp6T (2 ^ (64 - g)) k = grp6 g k := by
  rw [grp6_eq_P, grp6T]
  congr 1
  exact funext fun c ↦ propext (powOKT_two_pow hg c)

/-- The escape of a threshold group for bad values `P ⊆ E2^(k+1)`: `T/2^64 · |P| / |E2|^(k+1)`. -/
noncomputable def grpET (T k : ℕ) (P : (Fin (k + 1) → E2) → Prop) : ℝ≥0∞ := by
  classical
  exact (T : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 64 * ((univ.filter P).card : ℝ≥0∞) /
    (Fintype.card E2 : ℝ≥0∞) ^ (k + 1)

open Classical in
/-- **The escape of a threshold group is its count**: `grpEscP (powOKT T) k (P ∘ gv) ≤ grpET T k P` for
`T ≤ 2^64`. -/
theorem grpEscT_le {T : ℕ} (hT : T ≤ 2 ^ 64) (k : ℕ) (P : (Fin (k + 1) → E2) → Prop) :
    grpEscP (powOKT T) k (fun ys ↦ P (Whir.gv ys)) ≤ grpET T k P := by
  rw [grpEscP_eq_card]
  have hsub : (univ.filter fun w : Fin (k + 1) → E ↦
      powOKT T (w 0) ∧ P (Whir.gv (List.ofFn fun i ↦ e2OfE (w i)))).map (splitEquiv k).toEmbedding =
      (univ.filter P) ×ˢ (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < T) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Whir.gv_ofFn, powOKT, splitEquiv_symm_fst, splitEquiv_symm_snd]
    exact and_comm
  have hB : (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < T).card = T * 2 ^ (64 * k) := by
    have hm : (univ.filter fun z : Fin (k + 1) → K ↦ kToNat (z 0) < T).map
        (Fin.consEquiv fun _ ↦ K).symm.toEmbedding =
        (univ.filter fun a : K ↦ kToNat a < T) ×ˢ (univ : Finset (Fin k → K)) := by
      ext ⟨a, t⟩
      simp [Finset.mem_map_equiv, Fin.consEquiv]
    rw [← Finset.card_map (Fin.consEquiv fun _ ↦ K).symm.toEmbedding, hm, Finset.card_product,
      card_kToNat_ltT hT, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_K6, ← pow_mul]
  rw [← Finset.card_map (splitEquiv k).toEmbedding, hsub, Finset.card_product, hB]
  unfold grpET
  have hEn : (Fintype.card E) ^ (k + 1) = 2 ^ 64 * (Fintype.card E2) ^ (k + 1) * 2 ^ (64 * k) := by
    rw [card_E, card_E2, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hc : (Fintype.card E : ℝ≥0∞) ^ (k + 1) =
      (2 : ℝ≥0∞) ^ 64 * (Fintype.card E2 : ℝ≥0∞) ^ (k + 1) * (2 : ℝ≥0∞) ^ (64 * k) := by
    exact_mod_cast hEn
  -- `|P|·(T·2^(64k)) / (2^64·|E2|^(k+1)·2^(64k))`: cancel `2^(64k)`, split `(2^64·|E2|^(k+1))⁻¹`.
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow, ← mul_assoc,
    ← div_eq_mul_inv, ENNReal.mul_div_mul_right _ _ (by simp) (by simp), div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- **The group rule at a threshold** (`ChalIface.grpSpec`'s form, `chalE2.grpSpec` at `powOKT T`): from an
invariant of the commitments, the values are good, escape `e`, whenever the bad values' `grpET` is at most `e`. -/
noncomputable def grp6TSpec (T k : ℕ) (hT : T ≤ 2 ^ 64) (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → E2) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞) (he : e < 1)
    (hesc : ∀ cs, Inv cs → grpET T k (fun u ↦ ¬ Good u cs) ≤ e) :
    Spec (grp6T T k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (Whir.gv v) (commits h)) e 0 0 :=
  (Spec.exPre (Pre := fun cs₀ h ↦ Doomed (Whir.cmap cs₀) (Whir.onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
    (doomGrp6P (powOKT T) (εmax := e) (T₀ := 0) (Whir.cmap_stable cs₀) (Whir.cmap_card cs₀)
      (Whir.onTrue (¬ Inv cs₀)) (fun ys ↦ Whir.onTrue (¬ Good (Whir.gv ys) cs₀)) e (fun q hq ↦ by
        cases q with
        | false => exact absurd trivial hq
        | true =>
          exact (grpEscT_le hT k (fun u ↦ ¬ Good u cs₀)).trans
            (hesc cs₀ (not_not.mp hq))) he (by simp)).mono (fun _ h ↦ h)
      (fun ys h hp ↦ by
        obtain ⟨hc, hG⟩ := Whir.doomed_onTrue.mp hp.2
        rw [hc]
        exact not_not.mp hG) le_rfl le_rfl le_rfl).mono
    (fun h hI ↦ ⟨commits h, Whir.doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

end Lvm6

end ScopeLvm6FSGroupT
end BroadPackedBundle0171Part1
