-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE row 10 of `FORMAT6.md` §6.2
-- (`treeEnd6`, `Shape.tape`, `D = 24, S = 1`): constants off the claim, 8 plain rounds (4 low row
-- bits + top row bit + 3 slot bits for slots `0..7`), 64 slices, final check with `μ̃ · treeWt`;
-- slice point `ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]` on `M = P + 9 = κ + 4`.
import Lvm6KHead
import Lvm6KBits

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The tree inputs' bits -/

/-- Bit `z` of the stack's word `y`, in `E2`. -/
def cb (q : Stack) (z y : ℕ) : E2 := bitF ((q y).toBitVec.getLsbD z)

/-- The byte shift's pull-back is `w_{64o+z+8}` in both branches (`z < 64`). -/
theorem shW_eq (w : List E2) (o : ℕ) {z : ℕ} (hz : z < 64) : shW w o z = w.getD (64 * o + z + 8) 0 := by
  unfold shW
  split_ifs with h
  · rfl
  · congr 1; omega

/-- The input-map weight of the top half `t` (`pw^P` for `t = 0`, `pw^L` for `t = 1`). -/
def pwT (w : List E2) (t o z : ℕ) : E2 := if t = 0 then pwP w o z else pwL w o z

theorem pwT_zero (w : List E2) : pwT w 0 = pwP w := by funext o z; simp [pwT]
theorem pwT_one (w : List E2) : pwT w 1 = pwL w := by funext o z; simp [pwT]

/-- The input constant of the top half `t`. -/
def cT (w : List E2) (t : ℕ) : E2 := if t = 0 then cW w cPbits else cW w cLbits

/-- The weighted input bits of row `x`. -/
def Gs (κ : ℕ) (q : Stack) (w : List E2) (x : ℕ) : E2 :=
  ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (inTree κ q x) j)

/-- The top-half bit of row `x` (`0` on parent rows `x < 2^N`, `1` on leaf rows). -/
def tOf (N x : ℕ) : ℕ := if x < 2 ^ N then 0 else 1

/-- Row `x`'s slot bits weighted by `pwT` over slots `0..7`. -/
def Hx (N : ℕ) (q : Stack) (w : List E2) (t x : ℕ) : E2 :=
  ∑ o ∈ range 8, ∑ z ∈ range 64, pwT w t o z * cb q z (x + 2 ^ (N + 1) * o)

/-- The input map: the constant `C^t` plus the slot bits under `pw^t` (`slots 0..7`). -/
theorem Gs_eq (N : ℕ) (q : Stack) (w : List E2) (x : ℕ) :
    Gs (N + 1) q w x = cT w (tOf N x) + Hx N q w (tOf N x) x := by
  rw [Gs, inTree, Nat.add_sub_cancel, Hx, tOf]
  by_cases hx : x < 2 ^ N
  · rw [ite_eq_left hx, ite_eq_left hx, cT, pwT_zero, ite_eq_left rfl]
    have e : wordsAt (N + 1) q x 4 = fun m ↦ wordsAt (N + 1) q x 0 (4 + m) := by
      funext m; simp only [wordsAt, Nat.zero_add]
    rw [e]
    refine (wsum_node w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cPbits + ·) ?_)
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwP, ite_eq_left (Finset.mem_range.1 ho), shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb, wordsAt, Nat.zero_add]
    rfl
  · rw [ite_eq_right hx, ite_eq_right hx, cT, pwT_one, ite_eq_right one_ne_zero]
    refine (wsum_item w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cLbits + ·) ?_)
    rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add]
    have hhi : ∑ o ∈ range 4, ∑ z ∈ range 64, pwL w (4 + o) z * cb q z (x + 2 ^ (N + 1) * (4 + o)) = 0 :=
      Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [pwL, ite_eq_right (by omega), zero_mul]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwL, ite_eq_left (Finset.mem_range.1 ho), shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb, wordsAt, Nat.zero_add]
    rfl

/-! ## Sums -/

theorem list_sum_getD : ∀ l : List E2, l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', list_sum_getD l]
    simp [add_comm]

/-- A point `a ++ [e] ++ s` splits the index into `x + 2^α·t + 2^(α+1)·o`. -/
theorem split3 {α : ℕ} (a : List E2) (ha : a.length = α) (e : E2) (s : List E2) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ (α + 1 + s.length)), eqAtF (a ++ [e] ++ s) n * G n =
      ∑ o ∈ range (2 ^ s.length), eqAtF s o * ∑ t ∈ range 2, eqAtF [e] t *
        ∑ x ∈ range (2 ^ α), eqAtF a x * G (x + 2 ^ α * t + 2 ^ (α + 1) * o) := by
  have h1 : (a ++ [e]).length = α + 1 := by simp [ha]
  rw [col_splitF h1]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ ?_
  exact col_splitF (s := [e]) ha (fun x ↦ G (x + 2 ^ (α + 1) * o))

theorem sum_two (f : ℕ → E2) : ∑ t ∈ range 2, f t = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

theorem eq1_zero (r : E2) : eqAtF [r] 0 = 1 + r := by simp [eqAtF]
theorem eq1_one (r : E2) : eqAtF [r] 1 = r := by simp [eqAtF]

/-! ## The claim side (`Shape.tape`, `P` middle row bits, `κ = P + 5`) -/

/-- The claim's sum without the constants, over `(t, y, i)` (`x = i + 16·y + 2^(P+4)·t`). -/
def Tsum (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) : E2 :=
  ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
    ∑ i ∈ range 16, mu.getD i 0 * Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)

theorem tOf_idx {P i y t : ℕ} (hi : i < 16) (hy : y < 2 ^ P) (ht : t < 2) :
    tOf (P + 4) (i + 16 * y + 2 ^ (P + 4) * t) = t := by
  have e : 2 ^ (P + 4) = 16 * 2 ^ P := by rw [show P + 4 = 4 + P by ring, pow_add]; rfl
  rw [tOf, e]
  interval_cases t
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

/-- **The claim at depth 24 on the tree inputs** (`Shape.tape`): the constants' share plus `Tsum`. -/
theorem claimSum_tree {P : ℕ} (q : Stack) (rm : List E2) (hrm : rm.length = P) (rt : E2)
    {mu : List E2} (hmu : mu.length = 16) (w : List E2) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (rm ++ [rt]) mu w =
      sumF mu * ((1 + rt) * cW w cPbits + rt * cW w cLbits) + Tsum P q rm rt mu w := by
  have hs := col_splitF (s := [rt]) hrm (fun z ↦ ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P z i j))
  simp only [List.length_singleton, pow_one] at hs
  rw [claimSumF, hs]
  have hG : ∀ t ∈ range 2, ∀ y ∈ range (2 ^ P), ∀ i ∈ range 16,
      ∑ j ∈ range 1600, w.getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
        cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t) := by
    intro t ht y hy i hi
    have hidx : i + 16 * (y + 2 ^ P * t) = i + 16 * y + 2 ^ (P + 4) * t := by
      rw [show P + 4 = 4 + P by ring, pow_add]; ring
    have heq : (∑ j ∈ range 1600, w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j)) =
        Gs (P + 4 + 1) q w (i + 16 * y + 2 ^ (P + 4) * t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stAt_statesOfS_tape, Nat.sub_self, hidx]
      rfl
    rw [heq, Gs_eq, tOf_idx (Finset.mem_range.1 hi) (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)]
  have hstep : ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
      ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * (cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)) :=
    Finset.sum_congr rfl fun t ht ↦ congrArg _ (Finset.sum_congr rfl fun y hy ↦
      congrArg _ (Finset.sum_congr rfl fun i hi ↦ congrArg _ (hG t ht y hy i hi)))
  rw [hstep]
  have hsplit : ∀ (c : ℕ → E2) (H : ℕ → ℕ → ℕ → E2),
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * (c t + H t y i) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * c t +
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * H t y i := by
    intro c H
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit (fun t ↦ cT w t) (fun t y i ↦ Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)), Tsum]
  refine congrArg (· + _) ?_
  have hsy := sum_eqAtF rm
  rw [hrm] at hsy
  have hk : ∀ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
      ∑ i ∈ range 16, mu.getD i 0 * cT w t = eqAtF [rt] t * (cT w t * mu.sum) := by
    intro t _
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsy, one_mul, list_sum_getD, hmu]
    ring
  rw [Finset.sum_congr rfl hk, sum_two, eq1_zero, eq1_one, cT, cT, ite_eq_left rfl,
    ite_eq_right one_ne_zero, sumF_eq_sum]
  ring

/-! ## The sumcheck family (8 variables: 4 low row bits + top row bit + 3 slot bits) -/

/-- The weight of slice `z` at the sumcheck index `n = i + 16·t + 32·o` (`i < 16`, `t < 2`, `o < 8`). -/
def aE (rt : E2) (mu w : List E2) (z n : ℕ) : E2 :=
  mu.getD (n % 16) 0 * eqAtF [rt] (n / 16 % 2) * pwT w (n / 16 % 2) (n / 32) z

/-- Slice `z` at the sumcheck index `n = i + 16·t + 32·o`, the middle row bits bound to `rm`. -/
def bE (P : ℕ) (q : Stack) (rm : List E2) (z n : ℕ) : E2 :=
  ∑ y ∈ range (2 ^ P), eqAtF rm y *
    cb q z (n % 16 + 16 * y + 2 ^ (P + 4) * (n / 16 % 2) + 2 ^ (P + 5) * (n / 32))

/-- **The input end's sumcheck family** over 8 variables (4 low row bits, top row bit, 3 slot bits). -/
def FeF (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64, (∑ n ∈ range (2 ^ 8), eqAtF pt n * aE rt mu w z n) *
    ∑ n ∈ range (2 ^ 8), eqAtF pt n * bE P q rm z n) 8 acc

/-- The family has degree 2 in each variable. -/
theorem FeF_plain {β : Type} (P : ℕ) (stk : β → Stack) (rm : List E2) (rt : E2) (mu w : List E2) :
    PlainFamilyF (fun q acc ↦ FeF P (stk q) rm rt mu w acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 8), eqAtF pt n * aE rt mu w z n) *
        ∑ n ∈ range (2 ^ 8), eqAtF pt n * bE P (stk q) rm z n) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- The 8 sumcheck variables as `i + 16·t + 32·o`. -/
theorem sum8 (G : ℕ → E2) : ∑ u ∈ range (2 ^ 8), G u =
    ∑ o ∈ range 8, ∑ t ∈ range 2, ∑ i ∈ range 16, G (i + 16 * t + 32 * o) := by
  rw [show 2 ^ 8 = 32 * 8 from rfl, sum_range_mulW]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [show 32 = 16 * 2 from rfl, sum_range_mulW]

theorem idx8 {i t : ℕ} (o : ℕ) (hi : i < 16) (ht : t < 2) :
    (i + 16 * t + 32 * o) % 16 = i ∧ (i + 16 * t + 32 * o) / 16 % 2 = t ∧
      (i + 16 * t + 32 * o) / 32 = o :=
  ⟨by omega, by omega, by omega⟩

/-- Reordering five nested sums. -/
theorem perm5 (g : ℕ → ℕ → ℕ → ℕ → ℕ → E2) (A B C D E : Finset ℕ) :
    ∑ o ∈ D, ∑ t ∈ A, ∑ i ∈ C, ∑ z ∈ E, ∑ y ∈ B, g t y i o z =
      ∑ t ∈ A, ∑ y ∈ B, ∑ i ∈ C, ∑ o ∈ D, ∑ z ∈ E, g t y i o z := by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  have h1 : ∀ o i, ∑ z ∈ E, ∑ y ∈ B, g t y i o z = ∑ y ∈ B, ∑ z ∈ E, g t y i o z :=
    fun _ _ ↦ Finset.sum_comm
  simp only [h1]
  refine Finset.sum_comm.trans ?_
  have h2 : ∀ i, ∑ o ∈ D, ∑ y ∈ B, ∑ z ∈ E, g t y i o z = ∑ y ∈ B, ∑ o ∈ D, ∑ z ∈ E, g t y i o z :=
    fun _ ↦ Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

/-- **Before the rounds**: the family's sum over the cube is `Tsum`. -/
theorem FeF_nil (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) :
    FeF P q rm rt mu w [] = Tsum P q rm rt mu w := by
  rw [FeF, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 8), eqAtF (bitsF u 8) n * aE rt mu w z n) *
        ∑ n ∈ range (2 ^ 8), eqAtF (bitsF u 8) n * bE P q rm z n =
      ∑ z ∈ range 64, aE rt mu w z u * bE P q rm z u := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, sum8]
  have hab : ∀ o ∈ range 8, ∀ t ∈ range 2, ∀ i ∈ range 16,
      ∑ z ∈ range 64, aE rt mu w z (i + 16 * t + 32 * o) * bE P q rm z (i + 16 * t + 32 * o) =
      ∑ z ∈ range 64, ∑ y ∈ range (2 ^ P), eqAtF [rt] t * (eqAtF rm y * (mu.getD i 0 *
        (pwT w t o z * cb q z (i + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o)))) := by
    intro o _ t ht i hi
    obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hi) (Finset.mem_range.1 ht)
    simp only [aE, bE, e1, e2, e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun t ht ↦
    Finset.sum_congr rfl fun i hi ↦ hab o ho t ht i hi, perm5]
  simp only [Tsum, Hx, Finset.mul_sum]

/-! ## At the last point -/

/-- The last point as `(ϱ_low, ϱ_top, ϱ_slot)`. -/
theorem rho_split {ϱ : List E2} (hϱ : ϱ.length = 8) : ϱ = ϱ.take 4 ++ [ϱ.getD 4 0] ++ ϱ.drop 5 := by
  match ϱ, hϱ with
  | _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem rho_drop4 {ϱ : List E2} (hϱ : ϱ.length = 8) : ϱ.drop 4 = [ϱ.getD 4 0] ++ ϱ.drop 5 := by
  match ϱ, hϱ with
  | _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem split_rho {ϱ : List E2} (hϱ : ϱ.length = 8) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * G n =
      ∑ o ∈ range 8, eqAtF (ϱ.drop 5) o * ∑ t ∈ range 2, eqAtF [ϱ.getD 4 0] t *
        ∑ x ∈ range 16, eqAtF (ϱ.take 4) x * G (x + 16 * t + 32 * o) := by
  have h4 : (ϱ.take 4).length = 4 := by simp [hϱ]
  have h3 : (ϱ.drop 5).length = 3 := by simp [hϱ]
  have hs := split3 (ϱ.take 4) h4 (ϱ.getD 4 0) (ϱ.drop 5) G
  rw [← rho_split hϱ, h3] at hs
  exact hs

/-- **The weights at the last point** are the verifier's `μ̃ · treeWt`. -/
theorem aE_full {ϱ : List E2} (hϱ : ϱ.length = 8) (rt : E2) (mu w : List E2) (z : ℕ) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * aE rt mu w z n =
      MuTF mu (ϱ.take 4) * treeWt rt (ϱ.getD 4 0) w (ϱ.drop 5) z := by
  rw [split_rho hϱ]
  have hin : ∀ o t, t < 2 → ∑ x ∈ range 16, eqAtF (ϱ.take 4) x * aE rt mu w z (x + 16 * t + 32 * o) =
      eqAtF [rt] t * pwT w t o z * MuTF mu (ϱ.take 4) := by
    intro o t ht
    rw [MuTF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hx) ht
    rw [aE, e1, e2, e3]
    ring
  rw [Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦
    congrArg _ (hin o t (Finset.mem_range.1 ht)))]
  rw [treeWt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [sum_two, eq1_zero, eq1_one, eq1_zero, eq1_one, pwT_zero, pwT_one]
  ring

/-- **The slices at the last point**: slice `z` at `ϱ.take 4 ++ rm ++ ϱ.drop 4 ++ [0]` on `M = P + 9`. -/
theorem bE_full {P : ℕ} (q : Stack) {rm : List E2} (hrm : rm.length = P)
    {ϱ : List E2} (hϱ : ϱ.length = 8) (z : ℕ) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * bE P q rm z n =
      ∑ x ∈ range (2 ^ (P + 5 + 4)), eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4 ++ [0]) x *
        bitF ((q x).toBitVec.getLsbD z) := by
  have hlen : (ϱ.take 4 ++ rm ++ ϱ.drop 4).length = P + 8 := by simp [hrm, hϱ]; omega
  rw [show P + 5 + 4 = (P + 8) + 1 by omega, sum_eqAtF_append_zero hlen]
  have h4 : (ϱ.take 4).length = 4 := by simp [hϱ]
  have h3 : (ϱ.drop 5).length = 3 := by simp [hϱ]
  have h4m : (ϱ.take 4 ++ rm).length = 4 + P := by simp [hϱ, hrm]
  have hs2 := split3 (ϱ.take 4 ++ rm) h4m (ϱ.getD 4 0) (ϱ.drop 5) (cb q z)
  rw [h3, show 4 + P + 1 + 3 = P + 8 by ring] at hs2
  have hpt : ϱ.take 4 ++ rm ++ ϱ.drop 4 = ϱ.take 4 ++ rm ++ [ϱ.getD 4 0] ++ ϱ.drop 5 := by
    simp only [rho_drop4 hϱ, List.append_assoc]
  show _ = ∑ x ∈ range (2 ^ (P + 8)), eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4) x * cb q z x
  rw [hpt, hs2, split_rho hϱ]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_)
  have hc := col_splitF (s := rm) h4 (fun x ↦ cb q z (x + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o))
  rw [hrm] at hc
  rw [hc]
  simp only [bE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hx) (Finset.mem_range.1 ht)
  rw [e1, e2, e3]
  have ex : x + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o =
      x + 2 ^ 4 * y + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o := by
    rw [show P + 4 = 4 + P by ring, show P + 5 = 4 + P + 1 by ring]; rfl
  rw [ex]
  ring

/-! ## The two ends of the rounds -/

theorem take_succ_getD (l : List E2) {n : ℕ} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- The claim's point as `(r_mid, r_top)`. -/
theorem point_split {P : ℕ} {l : List E2} (hl : l.length = P + 1) :
    l = l.take P ++ [l.getD P 0] := by
  have h1 : l.take (P + 1) = l := List.take_of_length_le (by omega)
  rw [take_succ_getD l (by omega)] at h1
  exact h1.symm

/-- **The rounds' first claim**: if `value'` is the family's sum, the claim holds. -/
theorem claimTrue_of_treeV' {P : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim)
    (h : treeV' (P + 5) claim =
      FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights []) :
    ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P claim := by
  have hm : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hcs := claimSum_tree q _ hm (claim.point.getD P 0) hshape.1 claim.weights
  rw [← point_split hshape.2.1] at hcs
  rw [FeF_nil, treeV', Nat.add_sub_cancel] at h
  rw [ClaimTrueF, hcs, ← h]
  have h2 := CharTwo.add_self_eq_zero (sumF claim.mu *
    ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
      claim.point.getD P 0 * cW claim.weights cLbits))
  calc claim.value
      = claim.value + (sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits) +
        sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits)) := by rw [h2, add_zero]
    _ = _ := by ring

/-- **The final check**: with true slices at the slice point, the check gives the family at `ϱ`. -/
theorem final_tree {P : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) {ϱ s : List E2} (hϱ : ϱ.length = 8) (value : E2)
    (hs : SlicesTrue6 (P + 5 + 4) q (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]) s)
    (hc : multilinearEvalF claim.mu (ϱ.take 4) * ∑ z ∈ range 64, treeWt (claim.point.getD P 0)
      (ϱ.getD 4 0) claim.weights (ϱ.drop 5) z * s.getD z 0 = value) :
    value = FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ϱ := by
  have hrm : (claim.point.take P).length = P := by simp [hshape.2.1]
  rw [← hc, FeF, cubeSumF_full _ hϱ, multilinearEvalF_mu hshape.1 (by simp [hϱ]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [aE_full hϱ, bE_full q hrm hϱ, hs.2.2 z (Finset.mem_range.1 hz)]
  ring

/-! ## The input end in the doom calculus -/

/-- **Row 10 of the tree batch** (`treeEnd6`, `Shape.tape` `16:1` RMFE): from doom of the claim at
depth 24 on the tree inputs `inTree` to doom of the 64 slice claims at
`ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]`. -/
noncomputable def treeEndSpec {β : Type} {C : List Ev → Set β} [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) (P : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeF P claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (treeEnd6 (P + 5) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) (stk q) x) 24) P claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 8 ∧ en.pt.length = P + 5 + 4 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q) en.pt en.s ∧ R q) hist) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain P stk (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights)
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      errG_c2 8 [] (treeV' (P + 5) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ lv.2 = FeF P (stk q)
        (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q)
        (lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0]) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [Nat.add_sub_cancel] at hs hc
        rw [List.nil_append]
        exact final_tree (stk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0], s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.2.1]; omega, hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K
