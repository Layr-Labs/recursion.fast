-- New for lvm6 (Strike 2B): zero-midstate row 10 of `FORMAT6.md` §6.2 (`treeEnd6`, `D = 24, S = 1`):
-- constants off the claim, 4 plain rounds (top row bit + 3 slot bits for slots `0..7`), 64 slices,
-- final check with byte-shifted weights `pw^P`, `pw^L`; slice point `pt.take (κ-1) ++ ϱ ++ [0]` on `M = κ + 4`.
import Lvm6KHead
import Lvm6KBits

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (sbit)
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

/-! ## The claim side -/

/-- The claim's sum without the constants, over `(t, y)` (`x = y + 2^N·t`). -/
def Tsum (N : ℕ) (q : Stack) (rm : List E2) (rt : E2) (w : List E2) : E2 :=
  ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * Hx N q w t (y + 2 ^ N * t)

theorem tOf_idx {N y t : ℕ} (hy : y < 2 ^ N) (ht : t < 2) :
    tOf N (y + 2 ^ N * t) = t := by
  rw [tOf]
  interval_cases t
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

/-- **The claim at depth 24 on the tree inputs** (zero-midstate): the constants' share plus `Tsum`. -/
theorem claimSum_tree {N : ℕ} (q : Stack) (rm : List E2) (hrm : rm.length = N) (rt : E2)
    (w : List E2) :
    claimSumT (statesOfT (inTree (N + 1) q) 24) (N + 1) (rm ++ [rt]) w =
      (1 + rt) * cW w cPbits + rt * cW w cLbits + Tsum N q rm rt w := by
  have hs := col_splitF (s := [rt]) hrm (fun z ↦ ∑ j ∈ range 1600,
    w.getD j 0 * bitF (statesOfT (inTree (N + 1) q) 24 z j))
  simp only [List.length_singleton, pow_one] at hs
  rw [claimSumT, hs]
  have hG : ∀ t ∈ range 2, ∀ y ∈ range (2 ^ N),
      ∑ j ∈ range 1600, w.getD j 0 * bitF (statesOfT (inTree (N + 1) q) 24 (y + 2 ^ N * t) j) =
        cT w t + Hx N q w t (y + 2 ^ N * t) := by
    intro t ht y hy
    have heq : (∑ j ∈ range 1600, w.getD j 0 * bitF (statesOfT (inTree (N + 1) q) 24 (y + 2 ^ N * t) j)) =
        Gs (N + 1) q w (y + 2 ^ N * t) := rfl
    rw [heq, Gs_eq, tOf_idx (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)]
  have hstep : ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
        (∑ j ∈ range 1600, w.getD j 0 * bitF (statesOfT (inTree (N + 1) q) 24 (y + 2 ^ N * t) j)) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * (cT w t + Hx N q w t (y + 2 ^ N * t)) :=
    Finset.sum_congr rfl fun t ht ↦ congrArg _ (Finset.sum_congr rfl fun y hy ↦ congrArg _ (hG t ht y hy))
  rw [hstep]
  have hsplit : ∀ (c : ℕ → E2) (H : ℕ → ℕ → E2),
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * (c t + H t y) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * c t +
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * H t y := by
    intro c H
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit (fun t ↦ cT w t) (fun t y ↦ Hx N q w t (y + 2 ^ N * t)), Tsum]
  refine congrArg (· + _) ?_
  have hsy := sum_eqAtF rm
  rw [hrm] at hsy
  have hk : ∀ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * cT w t =
      eqAtF [rt] t * cT w t := by
    intro t _
    rw [← Finset.sum_mul, hsy, one_mul]
  rw [Finset.sum_congr rfl hk, sum_two, eq1_zero, eq1_one, cT, cT, ite_eq_left rfl, ite_eq_right one_ne_zero]

/-! ## The sumcheck family (4 variables: top row bit + 3 slot bits) -/

/-- The weight of slice `z` at the sumcheck index `n = t + 2·o` (`t < 2`, `o < 8`). -/
def aE (rt : E2) (w : List E2) (z n : ℕ) : E2 :=
  eqAtF [rt] (n % 2) * pwT w (n % 2) (n / 2) z

/-- Slice `z` at the sumcheck index `n = t + 2·o`, the low row bits bound to `rm`. -/
def bE (N : ℕ) (q : Stack) (rm : List E2) (z n : ℕ) : E2 :=
  ∑ y ∈ range (2 ^ N), eqAtF rm y *
    cb q z (y + 2 ^ N * (n % 2) + 2 ^ (N + 1) * (n / 2))

/-- **The input end's sumcheck family** over 4 variables (top row bit, 3 slot bits). -/
def FeF (N : ℕ) (q : Stack) (rm : List E2) (rt : E2) (w : List E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64, (∑ n ∈ range (2 ^ 4), eqAtF pt n * aE rt w z n) *
    ∑ n ∈ range (2 ^ 4), eqAtF pt n * bE N q rm z n) 4 acc

/-- The family has degree 2 in each variable. -/
theorem FeF_plain {β : Type} (N : ℕ) (stk : β → Stack) (rm : List E2) (rt : E2) (w : List E2) :
    PlainFamilyF (fun q acc ↦ FeF N (stk q) rm rt w acc) 2 4 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 4), eqAtF pt n * aE rt w z n) *
        ∑ n ∈ range (2 ^ 4), eqAtF pt n * bE N (stk q) rm z n) 4
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- The 4 sumcheck variables as `t + 2·o`. -/
theorem sum4 (G : ℕ → E2) : ∑ u ∈ range (2 ^ 4), G u =
    ∑ o ∈ range 8, ∑ t ∈ range 2, G (t + 2 * o) := by
  rw [show 2 ^ 4 = 2 * 8 from rfl, sum_range_mulW]

theorem idx4 {t : ℕ} (o : ℕ) (ht : t < 2) :
    (t + 2 * o) % 2 = t ∧ (t + 2 * o) / 2 = o :=
  ⟨by omega, by omega⟩

/-- Reordering four nested sums. -/
theorem perm4 (g : ℕ → ℕ → ℕ → ℕ → E2) (A B D E : Finset ℕ) :
    ∑ o ∈ D, ∑ t ∈ A, ∑ z ∈ E, ∑ y ∈ B, g t y o z =
      ∑ t ∈ A, ∑ y ∈ B, ∑ o ∈ D, ∑ z ∈ E, g t y o z := by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  have h1 : ∀ o, ∑ z ∈ E, ∑ y ∈ B, g t y o z = ∑ y ∈ B, ∑ z ∈ E, g t y o z :=
    fun _ ↦ Finset.sum_comm
  simp only [h1]
  exact Finset.sum_comm

/-- **Before the rounds**: the family's sum over the cube is `Tsum`. -/
theorem FeF_nil (N : ℕ) (q : Stack) (rm : List E2) (rt : E2) (w : List E2) :
    FeF N q rm rt w [] = Tsum N q rm rt w := by
  rw [FeF, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 4), ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 4), eqAtF (bitsF u 4) n * aE rt w z n) *
        ∑ n ∈ range (2 ^ 4), eqAtF (bitsF u 4) n * bE N q rm z n =
      ∑ z ∈ range 64, aE rt w z u * bE N q rm z u := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, sum4]
  have hab : ∀ o ∈ range 8, ∀ t ∈ range 2,
      ∑ z ∈ range 64, aE rt w z (t + 2 * o) * bE N q rm z (t + 2 * o) =
      ∑ z ∈ range 64, ∑ y ∈ range (2 ^ N), eqAtF [rt] t * (eqAtF rm y *
        (pwT w t o z * cb q z (y + 2 ^ N * t + 2 ^ (N + 1) * o))) := by
    intro o _ t ht
    obtain ⟨e1, e2⟩ := idx4 o (Finset.mem_range.1 ht)
    simp only [aE, bE, e1, e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun t ht ↦ hab o ho t ht, perm4]
  simp only [Tsum, Hx, Finset.mul_sum]

/-! ## At the last point -/

/-- The last point as `(ϱ_top, ϱ_slot)`. -/
theorem rho_split {ϱ : List E2} (hϱ : ϱ.length = 4) : ϱ = [ϱ.getD 0 0] ++ ϱ.drop 1 := by
  match ϱ, hϱ with
  | _ :: _, _ => rfl

theorem split_rho {ϱ : List E2} (hϱ : ϱ.length = 4) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ 4), eqAtF ϱ n * G n =
      ∑ o ∈ range 8, eqAtF (ϱ.drop 1) o * ∑ t ∈ range 2, eqAtF [ϱ.getD 0 0] t *
        G (t + 2 * o) := by
  have h1 : ([ϱ.getD 0 0] : List E2).length = 1 := rfl
  have h3 : (ϱ.drop 1).length = 3 := by simp [hϱ]
  have hs := col_splitF (s := ϱ.drop 1) h1 G
  rw [← rho_split hϱ, h3] at hs
  exact hs

/-- **The weights at the last point** are the verifier's `treeWt`. -/
theorem aE_full {ϱ : List E2} (hϱ : ϱ.length = 4) (rt : E2) (w : List E2) (z : ℕ) :
    ∑ n ∈ range (2 ^ 4), eqAtF ϱ n * aE rt w z n =
      treeWt rt (ϱ.getD 0 0) w (ϱ.drop 1) z := by
  rw [split_rho hϱ, treeWt]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [sum_two]
  obtain ⟨e10, e20⟩ := idx4 o (show 0 < 2 by norm_num)
  obtain ⟨e11, e21⟩ := idx4 o (show 1 < 2 by norm_num)
  rw [aE, aE, e10, e20, e11, e21, eq1_zero, eq1_one, eq1_zero, eq1_one, pwT_zero, pwT_one]
  ring

/-- **The slices at the last point**: the family's second factor is slice `z` at `rm ++ ϱ ++ [0]` on `M = N + 5`. -/
theorem bE_full {N : ℕ} (q : Stack) {rm : List E2} (hrm : rm.length = N)
    {ϱ : List E2} (hϱ : ϱ.length = 4) (z : ℕ) :
    ∑ n ∈ range (2 ^ 4), eqAtF ϱ n * bE N q rm z n =
      ∑ x ∈ range (2 ^ (N + 1 + 4)), eqAtF (rm ++ ϱ ++ [0]) x * bitF ((q x).toBitVec.getLsbD z) := by
  have hlen : (rm ++ ϱ).length = N + 4 := by simp [hrm, hϱ]
  rw [show N + 1 + 4 = (N + 4) + 1 by omega, sum_eqAtF_append_zero hlen]
  have h3 : (ϱ.drop 1).length = 3 := by simp [hϱ]
  have hs2 := split3 rm hrm (ϱ.getD 0 0) (ϱ.drop 1) (cb q z)
  rw [h3] at hs2
  have hpt : rm ++ ϱ = rm ++ [ϱ.getD 0 0] ++ ϱ.drop 1 := by
    rw [List.append_assoc, ← rho_split hϱ]
  show _ = ∑ x ∈ range (2 ^ (N + 4)), eqAtF (rm ++ ϱ) x * cb q z x
  rw [show N + 4 = N + 1 + 3 by omega, hpt, hs2, split_rho hϱ]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_)
  obtain ⟨e1, e2⟩ := idx4 o (Finset.mem_range.1 ht)
  simp only [bE, e1, e2]

/-! ## The two ends of the rounds -/

theorem take_succ_getD (l : List E2) {n : ℕ} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- The claim's point as `(r_low, r_top)`. -/
theorem point_split {N : ℕ} {l : List E2} (hl : l.length = N + 1) :
    l = l.take N ++ [l.getD N 0] := by
  have h1 : l.take (N + 1) = l := List.take_of_length_le (by omega)
  rw [take_succ_getD l (by omega)] at h1
  exact h1.symm

/-- **The rounds' first claim**: if `value'` is the family's sum, the claim holds. -/
theorem claimTrue_of_treeV' {N : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeT (N + 1) claim)
    (h : treeV' (N + 1) claim = FeF N q (claim.point.take N) (claim.point.getD N 0) claim.weights []) :
    ClaimTrueT (statesOfT (inTree (N + 1) q) 24) (N + 1) claim := by
  have hm : (claim.point.take N).length = N := by simp [hshape.1]
  have hcs := claimSum_tree q _ hm (claim.point.getD N 0) claim.weights
  rw [← point_split hshape.1] at hcs
  rw [FeF_nil, treeV', Nat.add_sub_cancel] at h
  rw [ClaimTrueT, hcs, ← h]
  have h2 : ∀ a : E2, a + a = 0 := CharTwo.add_self_eq_zero
  calc claim.value = claim.value + 0 + 0 := by simp
    _ = claim.value + ((1 + claim.point.getD N 0) * cW claim.weights cPbits +
          (1 + claim.point.getD N 0) * cW claim.weights cPbits) +
        (claim.point.getD N 0 * cW claim.weights cLbits +
          claim.point.getD N 0 * cW claim.weights cLbits) := by rw [h2, h2]
    _ = _ := by ring

/-- **The final check**: with true slices at `rm ++ ϱ ++ [0]`, the check gives the family at `ϱ`. -/
theorem final_tree {N : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeT (N + 1) claim) {ϱ s : List E2} (hϱ : ϱ.length = 4) (value : E2)
    (hs : SlicesTrue6 (N + 1 + 4) q (claim.point.take N ++ ϱ ++ [0]) s)
    (hc : ∑ z ∈ range 64, treeWt (claim.point.getD N 0)
      (ϱ.getD 0 0) claim.weights (ϱ.drop 1) z * s.getD z 0 = value) :
    value = FeF N q (claim.point.take N) (claim.point.getD N 0) claim.weights ϱ := by
  have hrm : (claim.point.take N).length = N := by simp [hshape.1]
  rw [← hc, FeF, cubeSumF_full _ hϱ]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [aE_full hϱ, bE_full q hrm hϱ, hs.2.2 z (Finset.mem_range.1 hz)]

/-! ## The input end in the doom calculus -/

/-- **Row 10 of the tree batch** (`treeEnd6`, zero-midstate): from doom of the claim at depth 24 on
the tree inputs `inTree` to doom of the 64 slice claims at `claim.point.take N ++ ϱ ++ [0]`. -/
noncomputable def treeEndSpec {β : Type} {C : List Ev → Set β} [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) (N : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeT (N + 1) claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (treeEnd6 (N + 1) claim)
      (Doomed C (fun q ↦ ClaimTrueT (statesOfT (inTree (N + 1) (stk q)) 24) (N + 1) claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 4 ∧ en.pt.length = N + 1 + 4 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (N + 1 + 4) (stk q) en.pt en.s ∧ R q) hist) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain N stk (claim.point.take N) (claim.point.getD N 0) claim.weights)
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      errG_c2 4 [] (treeV' (N + 1) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 4 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ lv.2 = FeF N (stk q)
        (claim.point.take N) (claim.point.getD N 0) claim.weights ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ SlicesTrue6 (N + 1 + 4) (stk q)
        (claim.point.take (N + 1 - 1) ++ lv.1 ++ [0]) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [Nat.add_sub_cancel] at hs
        rw [List.nil_append]
        exact final_tree (stk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take (N + 1 - 1) ++ lv.1 ++ [0], s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1], hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K
