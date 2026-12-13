-- New for lvm6 (Strike 2A): zero-RMFE row 10 of `FORMAT6.md` §6.2 (`treeEnd6`) in the doom calculus:
-- the constants off the claim, 7 plain rounds (the top row bit, 6 slot bits), 64 slices,
-- the final check with the byte-shifted weights `pw^P`, `pw^L` and the middle state's `pw^M`.
import Lvm6KHead
import Lvm6KBits

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape laneWord segStateS sbit)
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

theorem K_lane_toBitVec (a : K) : (K.lane a).toBitVec = a.toBitVec := rfl

/-- The input-map weight of the top half `t` (`pw^P` for `t = 0`, `pw^L` for `t = 1`). -/
def pwT (w : List E2) (t o z : ℕ) : E2 := if t = 0 then pwP w o z else pwL w o z

theorem pwT_zero (w : List E2) : pwT w 0 = pwP w := by funext o z; simp [pwT]
theorem pwT_one (w : List E2) : pwT w 1 = pwL w := by funext o z; simp [pwT]

/-- The input constant of the top half `t`. -/
def cT (w : List E2) (t : ℕ) : E2 := if t = 0 then cW w cPbits else cW w cLbits

/-- The weighted input bits of row `x` on segment `m`. -/
def Gs (κ : ℕ) (q : Stack) (w : List E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (Itree κ q m x) j)

/-- A sum over the 64 slots of a function supported on `[base, base + n)`. -/
theorem sum_window_at {base n : ℕ} (hb : base + n ≤ 64) (f : ℕ → E2) (g : ℕ → E2)
    (hg : ∀ o, g o = if base ≤ o ∧ o < base + n then f (o - base) else 0) :
    ∑ o ∈ range 64, g o = ∑ o ∈ range n, f o := by
  obtain ⟨m, hm⟩ : ∃ m, 64 = base + (n + m) := ⟨64 - base - n, by omega⟩
  rw [hm, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range base, g o = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by rw [hg, ite_eq_right (by have := Finset.mem_range.1 ho; omega)]
  have h3 : ∑ o ∈ range m, g (base + (n + o)) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [hg, ite_eq_right (by omega)]
  rw [h1, h3, zero_add, add_zero]
  exact Finset.sum_congr rfl fun o ho ↦ by
    rw [hg, ite_eq_left (by have := Finset.mem_range.1 ho; omega), Nat.add_sub_cancel_left]

/-- **Segment 0** (the input map): the constant `C^t` plus the slot bits under `pw^t`
(`wsum_node` on the parent rows, `wsum_item` on the leaf rows). -/
theorem Gs_zero (N : ℕ) (q : Stack) (w : List E2) (x : ℕ) :
    Gs (N + 1) q w 0 x = cT w (if x < 2 ^ N then 0 else 1) +
      ∑ o ∈ range 64, ∑ z ∈ range 64, pwT w (if x < 2 ^ N then 0 else 1) o z *
        cb q z (x + 2 ^ (N + 1) * o) := by
  have hI : Itree (N + 1) q 0 x = inTree (N + 1) q x := ite_eq_left rfl
  rw [Gs, hI, inTree, Nat.add_sub_cancel]
  by_cases hx : x < 2 ^ N
  · rw [ite_eq_left hx, ite_eq_left hx, cT, pwT_zero, ite_eq_left rfl]
    have e : wordsAt (N + 1) q x 13 = fun m ↦ wordsAt (N + 1) q x 9 (4 + m) := by
      funext m; simp only [wordsAt, show 9 + (4 + m) = 13 + m by omega]
    rw [e]
    refine (wsum_node w (wordsAt (N + 1) q x 9)).trans (congrArg (cW w cPbits + ·) ?_)
    refine (sum_window_at (base := 9) (n := 8) (by norm_num) _ _ fun o ↦ ?_).symm
    unfold pwP
    split_ifs with ho
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [shW_eq _ _ (Finset.mem_range.1 hz)]
      simp only [cb, wordsAt, show 9 + (o - 9) = o by omega]
      rfl
    · simp
  · rw [ite_eq_right hx, ite_eq_right hx, cT, pwT_one, ite_eq_right one_ne_zero]
    refine (wsum_item w (wordsAt (N + 1) q x 9)).trans (congrArg (cW w cLbits + ·) ?_)
    refine (sum_window_at (base := 9) (n := 4) (by norm_num) _ _ fun o ↦ ?_).symm
    unfold pwL
    split_ifs with ho
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [shW_eq _ _ (Finset.mem_range.1 hz)]
      simp only [cb, wordsAt, show 9 + (o - 9) = o by omega]
      rfl
    · simp

/-- **Segment 1** (the committed middle state): slots `17 … 41` under `pw^M`. -/
theorem Gs_one (κ : ℕ) (q : Stack) (w : List E2) (x : ℕ) :
    Gs κ q w 1 x = ∑ o ∈ range 64, ∑ z ∈ range 64, pwM w o z * cb q z (x + 2 ^ κ * o) := by
  rw [Gs, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  have e : ∀ l ∈ range 25, ∑ z ∈ range 64, w.getD (64 * l + z) 0 * bitF (sbit (Itree κ q 1 x) (64 * l + z)) =
      ∑ z ∈ range 64, pwM w (17 + l) z * cb q z (x + 2 ^ κ * (17 + l)) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [pwM, ite_eq_left (by omega), sbit, show (64 * l + z) / 64 = l by omega,
      show (64 * l + z) % 64 = z by omega, show 17 + l - 17 = l by omega]
    have hw := laneWord_Itree_one κ q x hl'
    have hl2 : Keccak.lane (Itree κ q 1 x) l = K.lane (q (x + 2 ^ κ * (17 + l))) := by
      rw [← hw, laneWord, Lvm.KG.lane_ofLane']
    rw [hl2, K_lane_toBitVec]
    rfl
  rw [Finset.sum_congr rfl e]
  rw [show 64 = 17 + (25 + 22) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range 17, ∑ z ∈ range 64, pwM w o z * cb q z (x + 2 ^ κ * o) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [pwM, ite_eq_right (by have := Finset.mem_range.1 ho; omega), zero_mul]
  have h3 : ∑ o ∈ range 22, ∑ z ∈ range 64, pwM w (17 + (25 + o)) z * cb q z (x + 2 ^ κ * (17 + (25 + o))) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [pwM, ite_eq_right (by omega), zero_mul]
  rw [h1, h3, zero_add, add_zero]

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

/-- The top-half bit of row `x` (`0` on the parent rows `x < 2^N`, `1` on the leaf rows). -/
def tOf (N x : ℕ) : ℕ := if x < 2 ^ N then 0 else 1

/-- The weight of slot `o`, bit `z`, on the top half `t`, the two segments folded by `r'_seg`. -/
def wtX (rs : E2) (w : List E2) (t o z : ℕ) : E2 := (1 + rs) * pwT w t o z + rs * pwM w o z

/-- Row `x`'s slot bits weighted by `wtX`. -/
def Hx (N : ℕ) (q : Stack) (rs : E2) (w : List E2) (t x : ℕ) : E2 :=
  ∑ o ∈ range 64, ∑ z ∈ range 64, wtX rs w t o z * cb q z (x + 2 ^ (N + 1) * o)

/-- The two segments folded by `r'_seg`: the constants' share plus `Hx`. -/
theorem Gs_comb (N : ℕ) (q : Stack) (rs : E2) (w : List E2) (x : ℕ) :
    (1 + rs) * Gs (N + 1) q w 0 x + rs * Gs (N + 1) q w 1 x =
      (1 + rs) * cT w (tOf N x) + Hx N q rs w (tOf N x) x := by
  rw [Gs_zero, Gs_one, Hx, tOf]
  simp only [wtX, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring

/-- The claim's sum without the constants, over `(t, y)` (`x = y + 2^N·t`). -/
def Tsum (N : ℕ) (q : Stack) (rm : List E2) (rt rs : E2) (w : List E2) : E2 :=
  ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * Hx N q rs w t (y + 2 ^ N * t)

theorem idx_split {N y t m : ℕ} (hy : y < 2 ^ N) (ht : t < 2) :
    (y + 2 ^ N * t + 2 ^ (N + 1) * m) / 2 ^ (N + 1) = m ∧
      (y + 2 ^ N * t + 2 ^ (N + 1) * m) % 2 ^ (N + 1) = y + 2 ^ N * t := by
  have hlt : y + 2 ^ N * t < 2 ^ (N + 1) := by
    rw [pow_succ]; interval_cases t <;> omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem tOf_idx {N y t : ℕ} (hy : y < 2 ^ N) (ht : t < 2) :
    tOf N (y + 2 ^ N * t) = t := by
  rw [tOf]
  interval_cases t
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

/-- **The claim at depth 12 on the tree inputs** (zero-RMFE): the constants' share plus `Tsum`. -/
theorem claimSum_tree {N : ℕ} (q : Stack) (rm : List E2) (hrm : rm.length = N) (rt rs : E2)
    (w : List E2) :
    claimSumT (statesOfT (Itree (N + 1) q) 12) (N + 1) (rm ++ [rt] ++ [rs]) w =
      (1 + rs) * ((1 + rt) * cW w cPbits + rt * cW w cLbits) +
        Tsum N q rm rt rs w := by
  have hs := split3 rm hrm rt [rs] (fun z ↦ ∑ j ∈ range 1600,
    w.getD j 0 * bitF (statesOfT (Itree (N + 1) q) 12 (z / 2 ^ (N + 1)) (z % 2 ^ (N + 1)) j))
  simp only [List.length_singleton, pow_one] at hs
  rw [claimSumT, hs, sum_two, eq1_zero, eq1_one]
  have hG : ∀ m < 2, ∀ t ∈ range 2, ∀ y ∈ range (2 ^ N),
      ∑ j ∈ range 1600, w.getD j 0 * bitF (statesOfT (Itree (N + 1) q) 12
          ((y + 2 ^ N * t + 2 ^ (N + 1) * m) / 2 ^ (N + 1))
          ((y + 2 ^ N * t + 2 ^ (N + 1) * m) % 2 ^ (N + 1)) j) =
        Gs (N + 1) q w m (y + 2 ^ N * t) := by
    intro m _ t ht y hy
    obtain ⟨h1, h2⟩ := idx_split (m := m) (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)
    rw [h1, h2]
    rfl
  have e0 : ∀ m < 2, (∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (statesOfT (Itree (N + 1) q) 12
          ((y + 2 ^ N * t + 2 ^ (N + 1) * m) / 2 ^ (N + 1))
          ((y + 2 ^ N * t + 2 ^ (N + 1) * m) % 2 ^ (N + 1)) j)) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
        Gs (N + 1) q w m (y + 2 ^ N * t) :=
    fun m hm ↦ Finset.sum_congr rfl fun t ht ↦ congrArg _ (Finset.sum_congr rfl fun y hy ↦
      congrArg _ (hG m hm t ht y hy))
  rw [e0 0 (by norm_num), e0 1 (by norm_num)]
  have comb : (1 + rs) * (∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
        Gs (N + 1) q w 0 (y + 2 ^ N * t)) +
      rs * (∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
        Gs (N + 1) q w 1 (y + 2 ^ N * t)) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y *
        ((1 + rs) * cT w t + Hx N q rs w t (y + 2 ^ N * t)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hc := Gs_comb N q rs w (y + 2 ^ N * t)
    rw [tOf_idx (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)] at hc
    linear_combination (eqAtF [rt] t * eqAtF rm y) * hc
  rw [comb]
  have hsplit : ∀ (c : ℕ → E2) (H : ℕ → ℕ → E2),
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * (c t + H t y) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * c t +
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * H t y := by
    intro c H
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit (fun t ↦ (1 + rs) * cT w t) (fun t y ↦ Hx N q rs w t (y + 2 ^ N * t)), Tsum]
  refine congrArg (· + _) ?_
  have hsy := sum_eqAtF rm
  rw [hrm] at hsy
  have hk : ∀ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ N), eqAtF rm y * ((1 + rs) * cT w t) =
      eqAtF [rt] t * ((1 + rs) * cT w t) := by
    intro t _
    rw [← Finset.sum_mul, hsy, one_mul]
  rw [Finset.sum_congr rfl hk, sum_two, eq1_zero, eq1_one, cT, cT, ite_eq_left rfl, ite_eq_right one_ne_zero]
  ring

/-! ## The sumcheck family (7 variables: top row bit + 6 slot bits) -/

/-- The weight of slice `z` at the sumcheck index `n = t + 2·o`. -/
def aE (rt rs : E2) (w : List E2) (z n : ℕ) : E2 :=
  eqAtF [rt] (n % 2) * wtX rs w (n % 2) (n / 2) z

/-- Slice `z` at the sumcheck index `n = t + 2·o`, the low row bits bound to `rm`. -/
def bE (N : ℕ) (q : Stack) (rm : List E2) (z n : ℕ) : E2 :=
  ∑ y ∈ range (2 ^ N), eqAtF rm y *
    cb q z (y + 2 ^ N * (n % 2) + 2 ^ (N + 1) * (n / 2))

/-- **The input end's sumcheck family** over 7 variables (top row bit, 6 slot bits). -/
def FeF (N : ℕ) (q : Stack) (rm : List E2) (rt rs : E2) (w : List E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64, (∑ n ∈ range (2 ^ 7), eqAtF pt n * aE rt rs w z n) *
    ∑ n ∈ range (2 ^ 7), eqAtF pt n * bE N q rm z n) 7 acc

/-- The family has degree 2 in each variable. -/
theorem FeF_plain {β : Type} (N : ℕ) (stk : β → Stack) (rm : List E2) (rt rs : E2) (w : List E2) :
    PlainFamilyF (fun q acc ↦ FeF N (stk q) rm rt rs w acc) 2 7 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 7), eqAtF pt n * aE rt rs w z n) *
        ∑ n ∈ range (2 ^ 7), eqAtF pt n * bE N (stk q) rm z n) 7
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- The 7 sumcheck variables as `t + 2·o`. -/
theorem sum7 (G : ℕ → E2) : ∑ u ∈ range (2 ^ 7), G u =
    ∑ o ∈ range 64, ∑ t ∈ range 2, G (t + 2 * o) := by
  rw [show 2 ^ 7 = 2 * 64 from rfl, sum_range_mulW]

theorem idx7 {t : ℕ} (o : ℕ) (ht : t < 2) :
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
theorem FeF_nil (N : ℕ) (q : Stack) (rm : List E2) (rt rs : E2) (w : List E2) :
    FeF N q rm rt rs w [] = Tsum N q rm rt rs w := by
  rw [FeF, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 7), ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 7), eqAtF (bitsF u 7) n * aE rt rs w z n) *
        ∑ n ∈ range (2 ^ 7), eqAtF (bitsF u 7) n * bE N q rm z n =
      ∑ z ∈ range 64, aE rt rs w z u * bE N q rm z u := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, sum7]
  have hab : ∀ o ∈ range 64, ∀ t ∈ range 2,
      ∑ z ∈ range 64, aE rt rs w z (t + 2 * o) * bE N q rm z (t + 2 * o) =
      ∑ z ∈ range 64, ∑ y ∈ range (2 ^ N), eqAtF [rt] t * (eqAtF rm y *
        (wtX rs w t o z * cb q z (y + 2 ^ N * t + 2 ^ (N + 1) * o))) := by
    intro o _ t ht
    obtain ⟨e1, e2⟩ := idx7 o (Finset.mem_range.1 ht)
    simp only [aE, bE, e1, e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun t ht ↦ hab o ho t ht, perm4]
  simp only [Tsum, Hx, Finset.mul_sum]

/-! ## At the last point -/

/-- The last point as `(ϱ_top, ϱ_slot)`. -/
theorem rho_split {ϱ : List E2} (hϱ : ϱ.length = 7) : ϱ = [ϱ.getD 0 0] ++ ϱ.drop 1 := by
  match ϱ, hϱ with
  | _ :: _, _ => rfl

theorem split_rho {ϱ : List E2} (hϱ : ϱ.length = 7) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ 7), eqAtF ϱ n * G n =
      ∑ o ∈ range 64, eqAtF (ϱ.drop 1) o * ∑ t ∈ range 2, eqAtF [ϱ.getD 0 0] t *
        G (t + 2 * o) := by
  have h1 : ([ϱ.getD 0 0] : List E2).length = 1 := rfl
  have h6 : (ϱ.drop 1).length = 6 := by simp [hϱ]
  have hs := col_splitF (s := ϱ.drop 1) h1 G
  rw [← rho_split hϱ, h6] at hs
  exact hs

/-- **The weights at the last point** are the verifier's `treeWt`. -/
theorem aE_full {ϱ : List E2} (hϱ : ϱ.length = 7) (rt rs : E2) (w : List E2) (z : ℕ) :
    ∑ n ∈ range (2 ^ 7), eqAtF ϱ n * aE rt rs w z n =
      treeWt rs rt (ϱ.getD 0 0) w (ϱ.drop 1) z := by
  rw [split_rho hϱ, treeWt]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [sum_two]
  obtain ⟨e10, e20⟩ := idx7 o (show 0 < 2 by norm_num)
  obtain ⟨e11, e21⟩ := idx7 o (show 1 < 2 by norm_num)
  rw [aE, aE, e10, e20, e11, e21, eq1_zero, eq1_one, eq1_zero, eq1_one, wtX, wtX, pwT_zero, pwT_one]
  linear_combination (eqAtF (ϱ.drop 1) o * rs * pwM w o z * ϱ.getD 0 0 * rt) *
    (CharTwo.two_eq_zero : (2 : E2) = 0)

/-- **The slices at the last point**: the family's second factor is slice `z` at `rm ++ ϱ`. -/
theorem bE_full {N : ℕ} (q : Stack) {rm : List E2} (hrm : rm.length = N)
    {ϱ : List E2} (hϱ : ϱ.length = 7) (z : ℕ) :
    ∑ n ∈ range (2 ^ 7), eqAtF ϱ n * bE N q rm z n =
      ∑ x ∈ range (2 ^ (N + 1 + 6)), eqAtF (rm ++ ϱ) x * bitF ((q x).toBitVec.getLsbD z) := by
  have h6 : (ϱ.drop 1).length = 6 := by simp [hϱ]
  have hs2 := split3 rm hrm (ϱ.getD 0 0) (ϱ.drop 1) (cb q z)
  rw [h6] at hs2
  have hpt : rm ++ ϱ = rm ++ [ϱ.getD 0 0] ++ ϱ.drop 1 := by
    rw [List.append_assoc, ← rho_split hϱ]
  show _ = ∑ x ∈ range (2 ^ (N + 1 + 6)), eqAtF (rm ++ ϱ) x * cb q z x
  rw [hpt, hs2, split_rho hϱ]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_)
  obtain ⟨e1, e2⟩ := idx7 o (Finset.mem_range.1 ht)
  simp only [bE, e1, e2]

/-! ## The two ends of the rounds -/

theorem take_succ_getD (l : List E2) {n : ℕ} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- The claim's point as `(r_low, r_top, r'_seg)`. -/
theorem point_split {N : ℕ} {l : List E2} (hl : l.length = N + 1 + 1) :
    l = l.take N ++ [l.getD N 0] ++ [l.getD (N + 1) 0] := by
  have h1 : l.take (N + 1 + 1) = l := List.take_of_length_le (by omega)
  rw [take_succ_getD l (by omega), take_succ_getD l (by omega)] at h1
  exact h1.symm

/-- **The rounds' first claim**: if `value'` is the family's sum, the claim holds. -/
theorem claimTrue_of_treeV' {N : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeT (N + 1) claim)
    (h : treeV' (N + 1) claim = FeF N q (claim.point.take N) (claim.point.getD N 0)
      (claim.point.getD (N + 1) 0) claim.weights []) :
    ClaimTrueT (statesOfT (Itree (N + 1) q) 12) (N + 1) claim := by
  have hm : (claim.point.take N).length = N := by simp [hshape.1]; omega
  have hcs := claimSum_tree q _ hm (claim.point.getD N 0) (claim.point.getD (N + 1) 0) claim.weights
  rw [← point_split hshape.1] at hcs
  rw [FeF_nil, treeV', Nat.add_sub_cancel] at h
  rw [ClaimTrueT, hcs, eq_sub_of_add_eq h, CharTwo.sub_eq_add, add_comm]

/-- **The final check**: with true slices at `rm ++ ϱ`, the check gives the family at `ϱ`. -/
theorem final_tree {N : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeT (N + 1) claim) {ϱ s : List E2} (hϱ : ϱ.length = 7) (value : E2)
    (hs : SlicesTrue6 (N + 1 + 6) q (claim.point.take N ++ ϱ) s)
    (hc : ∑ z ∈ range 64, treeWt (claim.point.getD (N + 1) 0)
      (claim.point.getD N 0) (ϱ.getD 0 0) claim.weights (ϱ.drop 1) z * s.getD z 0 = value) :
    value = FeF N q (claim.point.take N) (claim.point.getD N 0) (claim.point.getD (N + 1) 0)
      claim.weights ϱ := by
  have hrm : (claim.point.take N).length = N := by simp [hshape.1]; omega
  rw [← hc, FeF, cubeSumF_full _ hϱ]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [aE_full hϱ, bE_full q hrm hϱ, hs.2.2 z (Finset.mem_range.1 hz)]

/-! ## The input end in the doom calculus -/

/-- **Row 10 of the tree batch** (`treeEnd6`, zero-RMFE): from doom of the claim at depth 12 on
the tree inputs `Itree` to doom of the 64 slice claims at `claim.point.take N ++ ϱ`. -/
noncomputable def treeEndSpec {β : Type} {C : List Ev → Set β} [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) (N : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeT (N + 1) claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (treeEnd6 (N + 1) claim)
      (Doomed C (fun q ↦ ClaimTrueT (statesOfT (Itree (N + 1) (stk q)) 12) (N + 1) claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 7 ∧ en.pt.length = N + 1 + 6 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (N + 1 + 6) (stk q) en.pt en.s ∧ R q) hist) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain N stk (claim.point.take N) (claim.point.getD N 0) (claim.point.getD (N + 1) 0)
        claim.weights) (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      errG_c2 7 [] (treeV' (N + 1) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 7 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ lv.2 = FeF N (stk q)
        (claim.point.take N) (claim.point.getD N 0) (claim.point.getD (N + 1) 0)
        claim.weights ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ SlicesTrue6 (N + 1 + 6) (stk q)
        (claim.point.take (N + 1 - 1) ++ lv.1) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [Nat.add_sub_cancel] at hs
        rw [List.nil_append]
        exact final_tree (stk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take (N + 1 - 1) ++ lv.1, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1]; omega, hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K
