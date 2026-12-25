import PackedBundle0194
import PackedBundle0160Part2
import Lvm6KMultiShapeB

section BroadPackedBundle0197
section ScopeLvm6KBridge
-- New for lvm6 K1: `TreeSpecStmt` (season 1's doom-spec shape) gives WP S's `Stmt.treeSpec treeProgS`.


/-!
# The bridge to WP S's `Stmt.treeSpec`

* `doomSpec_of`: a specification in season 1's shape (every stable candidate map on a finite type
  with at most one candidate, follower lead `0`) gives S's `DoomSpec` (a candidate map stable only
  after histories satisfying a guard `G`, candidates in `Stack`). Per start `h₀`, the constant map
  on the subtype `C h₀` is stable and finite; the fields of a `Spec` speak of one start at a time.
* `eqPt_boolPt`: S's weights `eqPt a (boolPt n x)` are `eqAtF a x`.
* **`tree_bridge : TreeBridgeStmt`**: `treeSpec` at every `κ ≥ 5` gives `Stmt.treeSpec treeProgS`.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal

/-! ## The doom calculus: season 1's shape to S's -/

theorem εS_eq_εI : εS = εI := rfl

open Classical in
/-- **Season 1's doom-spec shape gives S's `DoomSpec`.** -/
theorem doomSpec_of {α : Type} {p : VerifierProgram α} {Good : Stack → Prop}
    {Holds : α → Stack → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
      ∀ (stk : β → Stack) (R : β → Prop),
        Nonempty (Spec p (Doomed C (fun q ↦ Good (stk q) ∧ R q))
          (fun out hist ↦ Doomed C (fun q ↦ Holds out (stk q) ∧ R q) hist) εS 0 0)) :
    DoomSpec p Good Holds := by
  intro C R G hG hsub
  let C' : List Ev → Set Stack := fun h₀ ↦ {q | G h₀ ∧ q ∈ C h₀}
  have hsub' : ∀ h₀, (C' h₀).Subsingleton := fun h₀ _ ha _ hb ↦ hsub h₀ ha.1 ha.2 hb.2
  have hfin : ∀ h₀, Finite ↥(C' h₀) := fun h₀ ↦ (hsub' h₀).finite.to_subtype
  have hcard : ∀ h₀ (hh : List Ev), (Set.univ : Set ↥(C' h₀)).ncard ≤ 1 := fun h₀ _ ↦ by
    rw [Set.ncard_univ]
    haveI : Subsingleton ↥(C' h₀) := Set.subsingleton_coe _ |>.2 (hsub' h₀)
    haveI := hfin h₀
    exact Finite.card_le_one_iff_subsingleton.2 inferInstance
  let S : ∀ h₀ : List Ev, Spec p
      (Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Good q.1 ∧ R q.1))
      (fun out hist ↦ Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Holds out q.1 ∧ R q.1)
        hist) εS 0 0 :=
    fun h₀ ↦ (@H ↥(C' h₀) (hfin h₀) (fun _ ↦ Set.univ) (fun _ _ _ ↦ rfl) (hcard h₀) Subtype.val
      (fun q ↦ R q.1)).some
  refine ⟨{
    D := fun h₀ l ↦ G h₀ ∧ (S h₀).D h₀ l
    V := fun h₀ l ↦ if G h₀ then (S h₀).V h₀ l else 1
    le_one := ?_, start_D := ?_, start_V := ?_, read := ?_, grind := ?_, commit := ?_,
    sample := ?_, query := ?_, moveEnd := ?_, retEnd := ?_, retDoom := ?_, post := ?_,
    bound := ?_ }⟩
  · intro h₀ l
    split_ifs
    · exact (S h₀).le_one h₀ l
    · exact le_rfl
  · intro h₀ hP
    exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq⟩
  · intro h₀ hP
    simp only [if_pos hP.1]
    exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq
  · intro h₀ l k x hl ha hD
    exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
  · intro h₀ l b k hl ha hD
    exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
  · intro h₀ l ht w k word hl ha hw hD
    exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
  · intro h₀ l k hl ha
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).sample hl ha
    · simp only [if_neg hg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))
  · intro h₀ l i ps k rows hl ha hans
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).query hl ha hans
    · simp only [if_neg hg, le_refl]
  · intro h₀ l q hl ha hm hD
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    simp only [if_pos hD.1]
    exact (S h₀).retDoom hl ha hD.2
  · intro h₀ l a hl ha hD q hq hh
    rw [hG h₀ l hD.1] at hq
    exact (S h₀).post hl ha hD.2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) hh
  · intro h₀ l hl hne hm hD
    simp only [if_pos hD.1]
    exact εS_eq_εI ▸ (S h₀).bound hl hne hm hD.2

/-! ## Claims: S's form and ours -/

theorem eqPt_boolPt : ∀ (a : List E2) (x : ℕ), eqPt a (boolPt a.length x) = eqAtF a x
  | [], _ => by simp [eqPt, boolPt, eqAtF]
  | r :: rs, x => by
    have hb : boolPt (rs.length + 1) x = (if x.testBit 0 then 1 else 0) :: boolPt rs.length (x / 2) := by
      simp only [boolPt, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp, Nat.testBit_succ]
    rw [List.length_cons, hb, eqPt, List.zipWith_cons_cons, List.prod_cons, ← eqPt,
      eqPt_boolPt rs (x / 2), eqAtF]
    congr 1
    rw [Nat.testBit_zero]
    by_cases h : x % 2 = 1 <;> simp [h, CharTwo.add_self_eq_zero]

theorem stepMleK_eq_holds (q : Stack) (c : SClaim) :
    (∑ x : Fin (2 ^ c.1.length), (fun pt ↦ eqPt c.1 pt) (boolPt c.1.length x) *
      algebraMap K E2 (q x)) = stepMleK c.1.length c.1 q := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt c.1 (boolPt c.1.length x) * algebraMap K E2 (q x))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [eqPt_boolPt]

theorem bitE_eq (w : K) (z : ℕ) : bitE w z = bitF (w.toBitVec.getLsbD z) := by
  unfold bitE bitF; rfl

theorem treeCols_len {κ : ℕ} (hκ : 1 ≤ κ) {out : TreeOut} (hs : TreeShape κ out) (h : Digest) :
    ∀ c ∈ treeCols κ h out, c.1.length = κ + 4 := by
  have hρ := hs.2.1
  intro c hc
  simp only [treeCols, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with (⟨m, -, rfl⟩ | ⟨m, -, rfl⟩) | ⟨m, -, rfl⟩ <;>
    simp [hρ] <;> omega

/-- S's claims at `κ + 4` variables give ours, with the lengths of the output. -/
theorem treeClaims_of_holds {κ : ℕ} (hκ : 1 ≤ κ) {out : TreeOut} (hs : TreeShape κ out) (h : Digest)
    (q : Stack) (hH : (toS κ h out).Holds (κ + 4) q) : TreeClaims κ q h out := by
  refine ⟨fun c hc ↦ ?_, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, fun i hi ↦ ?_⟩
  · have hl := treeCols_len hκ hs h c hc
    have := hH.2 _ (List.mem_map_of_mem (f := fun c ↦ ((fun pt ↦ eqPt c.1 pt), c.2))
      ((treeColsS_perm κ h out).mem_iff.2 hc))
    unfold StackClaim6.Holds at this
    refine ⟨hl, ?_⟩
    rw [← this, ← hl]
    exact (stepMleK_eq_holds q c).symm
  · have h1 := hH.1
    unfold SliceClaim.Holds at h1
    have := h1 ⟨i, hi⟩
    simp only [toS] at this
    rw [← this, Fin.sum_univ_eq_sum_range (fun x ↦ eqPt out.en.pt (boolPt (κ + 4) x) * bitE (q x) i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hs.2.2.2.2.2.2.2.1, eqPt_boolPt, bitE_eq]

/-! ## The bridge -/

/-- **The bridge**: `treeSpec` at every `κ ≥ 5` gives WP S's `Stmt.treeSpec treeProgS`. -/
theorem tree_bridge : TreeBridgeStmt := by
  intro H sh x
  by_cases hs : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN
  · simp only [treeProgS, if_pos hs]
    have hμ : sh.M = sh.logN + 1 + 4 := by omega
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    obtain ⟨S⟩ := H (sh.logN + 1) (by omega) C hst hcard stk x.h R 0 zero_le
    refine ⟨(S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq, hR⟩ ↦
      ⟨treeOkG_treeOkAt sh.logN (stk q) x.h hq, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun out ↦ (Spec.ret (Post := fun o hist ↦
        Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist) (toS (sh.logN + 1) x.h out)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hh, hR⟩ ↦
        ⟨treeClaims_of_holds (by omega) hd.1 x.h (stk q) (hμ ▸ hh), hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  · simp only [treeProgS, if_neg hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.K

end ScopeLvm6KBridge

section ScopeLvm6KEnd
-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE row 10 of `FORMAT6.md` §6.2
-- (`treeEnd6`, `Shape.tape`, `D = 24, S = 1`): constants off the claim, 8 plain rounds (4 low row
-- bits + top row bit + 3 slot bits for slots `0..7`), 64 slices, final check with `μ̃ · treeWt`;
-- slice point `ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]` on `M = P + 9 = κ + 4`.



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

end ScopeLvm6KEnd

section ScopeLvm6KFront
-- New for lvm6 (Strike 2B): zero-midstate tree batch front (`D = 24, S = 1`, slots `0..7`, `M = κ + 4`):
-- `δ`, wiring point `ρ`, `D^b`, fold challenge `u` — 8 zero-test tables (no `tabG`, no `midAgreeV`).


set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V
open RecursionFast
open Finset Polynomial
open scoped ENNReal

/-! ## Column claims at structured points (`M = κ + 4`, slots `0..7` in lower half) -/

theorem stepMle_rowpt {N : ℕ} (Q : Stack) {ρ : List E2} (hρ : ρ.length = N) {o : ℕ} (ho : o < 8) :
    stepMleK (N + 1 + 4) (ρ ++ [0] ++ bitsF o 3 ++ [0]) Q =
      ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * o)) := by
  have h0 : (ρ ++ [(0 : E2)] ++ bitsF o 3).length = N + 1 + 3 := by simp [hρ]
  rw [stepMleK, show N + 1 + 4 = (N + 1 + 3) + 1 by omega, sum_eqAtF_append_zero h0]
  have ha : (ρ ++ [(0 : E2)]).length = N + 1 := by simp [hρ]
  rw [show N + 1 + 3 = N + 1 + (bitsF o 3 : List E2).length by simp,
    col_splitF ha, bitsF_length, sum_eqAtF_bitsF (by omega)]
  generalize 2 ^ (N + 1) * o = c
  have e := col_splitF (h := N) (a := ρ) (s := [(0 : E2)]) hρ (fun x ↦ kF (Q (x + c)))
  simp only [List.length_singleton] at e
  rw [e, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp [eqAtF]

theorem stepMle_boolpt {κ : ℕ} (Q : Stack) {x o : ℕ} (hx : x < 2 ^ κ) (ho : o < 8) :
    stepMleK (κ + 4) (bitsF x κ ++ bitsF o 3 ++ [0] : List E2) Q = kF (Q (x + 2 ^ κ * o)) := by
  have h0 : (bitsF x κ ++ bitsF o 3 : List E2).length = κ + 3 := by simp
  rw [stepMleK, show κ + 4 = (κ + 3) + 1 by omega, sum_eqAtF_append_zero h0]
  rw [show κ + 3 = κ + (bitsF o 3 : List E2).length by simp,
    col_splitF (bitsF_length (F := E2) x κ), bitsF_length, sum_eqAtF_bitsF (F := E2) (by omega),
    sum_eqAtF_bitsF (F := E2) hx]

theorem stepMle_cons {N : ℕ} (u : E2) {ρ : List E2} (_hρ : ρ.length = N) (f : ℕ → K) :
    stepMleK (N + 1) (u :: ρ) f =
      (1 + u) * ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (f (2 * k)) +
        u * ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (f (2 * k + 1)) := by
  rw [stepMleK, sum_cube_succW, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [eqAtF_succ, if_neg (by omega), show 2 * k / 2 = k by omega]; ring
  · rw [eqAtF_succ, if_pos (by omega), show (2 * k + 1) / 2 = k by omega]; ring

/-! ## The 8 tables of the zero-midstate front -/

/-- (R): row 0's slots `4 … 7` are the words of `h`. -/
def RootOk (κ : ℕ) (Q : Stack) (h : Digest) : Prop := ∀ m < 4, Q (2 ^ κ * (4 + m)) = K.ofLane (dLane h m)

/-- (W) left at slot `m`, with `δ_m` on row 0. -/
def tabL (κ : ℕ) (Q : Stack) (δ : List K) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * m)) + kF (outW κ Q (2 * k) m) + (if k = 0 then kF (δ.getD m 0) else 0)

/-- (W) right at slot `4 + m`. -/
def tabR (κ : ℕ) (Q : Stack) (m k : ℕ) : E2 := kF (Q (k + 2 ^ κ * (4 + m))) + kF (outW κ Q (2 * k + 1) m)

/-- The 8 tables (4 left + 4 right; no middle-state tables). -/
def wTabs (κ : ℕ) (Q : Stack) (δ : List K) : List (ℕ → E2) :=
  (List.range 4).map (tabL κ Q δ) ++ (List.range 4).map (tabR κ Q)

variable {β : Type}

/-- Alive after part of `ρ`. -/
def AliveR (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (pre : List E2)
    (q : β) : Prop :=
  pre.length ≤ κ - 1 ∧ (∀ t ∈ wTabs κ (stk q) δ, ZeroOnF t pre (κ - 1)) ∧ RootOk κ (stk q) h ∧ R q

/-- The 8 wiring claims at `(ρ, 0, slot, 0)` on `κ + 4` vars. -/
def WireOk (κ : ℕ) (Q : Stack) (δ : List K) (ρ dd : List E2) : Prop :=
  (∀ m < 4, stepMleK (κ + 4) (ρ ++ [0] ++ bitsF m 3 ++ [0]) Q = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0)) ∧
    ∀ m < 4, stepMleK (κ + 4) (ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q = dd.getD (4 + m) 0

/-- Alive after `u` (no `midAgreeV`). -/
def AliveU (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (ρ dd : List E2)
    (u : E2) (q : β) : Prop :=
  WireOk κ (stk q) δ ρ dd ∧ RootOk κ (stk q) h ∧
    (∀ m < 4, stepMleK κ (u :: ρ) (fun x ↦ outW κ (stk q) x m) = (oLow u dd).getD m 0) ∧ R q

/-! ## Membership in the tables -/

theorem tabL_mem (κ : ℕ) (Q : Stack) (δ : List K) {m : ℕ} (hm : m < 4) : tabL κ Q δ m ∈ wTabs κ Q δ :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hm))

theorem tabR_mem (κ : ℕ) (Q : Stack) (δ : List K) {m : ℕ} (hm : m < 4) : tabR κ Q m ∈ wTabs κ Q δ :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hm))

theorem mem_wTabs {κ : ℕ} {Q : Stack} {δ : List K} {t : ℕ → E2} (ht : t ∈ wTabs κ Q δ) :
    (∃ m < 4, t = tabL κ Q δ m) ∨ (∃ m < 4, t = tabR κ Q m) := by
  simp only [wTabs, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Or.inl ⟨m, hm, rfl⟩
  · exact Or.inr ⟨m, hm, rfl⟩

theorem kF_inj {a b : K} (h : (kF a : E2) = kF b) : a = b := (algebraMap K E2).injective h

theorem eq_of_add_zero {a b : E2} (h : a + b = 0) : a = b := addF_eq_zero_iff.1 h

/-! ## The start: `TreeOkG` -/

/-- **Alive at the start is the tree relation.** -/
theorem treeOkG_of_aliveR {N : ℕ} {stk : β → Stack} {h : Digest} {R : β → Prop} {δ : List K} {q : β}
    (ha : AliveR (N + 1) stk h R δ [] q) : TreeOkG (N + 1) (stk q) h ∧ R q := by
  obtain ⟨-, hz, hroot, hR⟩ := ha
  have hz' : ∀ t ∈ wTabs (N + 1) (stk q) δ, ∀ v < 2 ^ N, t v = 0 := fun t ht ↦ by
    have := hz t ht
    rwa [Nat.add_sub_cancel, zeroOnF_nil] at this
  refine ⟨⟨fun k h1 hk m hm ↦ ?_, fun k hk m hm ↦ ?_, hroot⟩, hR⟩
  · rw [Nat.add_sub_cancel] at hk
    have := hz' _ (tabL_mem _ _ δ hm) k hk
    rw [tabL, if_neg (by omega), add_zero] at this
    exact kF_inj (eq_of_add_zero this)
  · rw [Nat.add_sub_cancel] at hk
    have := hz' _ (tabR_mem _ _ δ hm) k hk
    exact kF_inj (eq_of_add_zero this)

/-! ## Escapes -/

/-- **One coordinate of `ρ`** escapes at `errG 0 1`. -/
theorem aliveR_escape {N : ℕ} (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K)
    (acc : List E2) (q : β) (hq : ¬ AliveR (N + 1) stk h R δ acc q) :
    avgE (fun c ↦ indE (powOK 0 c ∧ AliveR (N + 1) stk h R δ (acc ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG 0 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have hN : N + 1 - 1 = N := by omega
  simp only [AliveR, hN] at hq ⊢
  by_cases hl : acc.length < N
  · by_cases hRR : RootOk (N + 1) (stk q) h ∧ R q
    · have : ¬ ∀ t ∈ wTabs (N + 1) (stk q) δ, ZeroOnF t acc N :=
        fun hz ↦ hq ⟨hl.le, hz, hRR.1, hRR.2⟩
      push_neg at this
      obtain ⟨t, ht, hnz⟩ := this
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1 t ht⟩).trans
        (zeroOnG_escape (g := 0) (by norm_num) t hl hnz)
    · exact zero_bound _ fun c hc ↦ hRR ⟨hc.2.2.2.1, hc.2.2.2.2⟩
  · exact zero_bound _ fun c hc ↦ by
      have := hc.2.1
      rw [List.length_append, List.length_singleton] at this
      omega

/-- A nonzero affine polynomial `(1 + u)·a + u·b` vanishes at an accepted draw with probability at
most `errG g 1`. -/
theorem affine_escape {g : ℕ} (hg : g ≤ 64) {a b : E2} (hab : ¬ (a = 0 ∧ b = 0)) (P : E2 → Prop)
    (hP : ∀ u, P u → (1 + u) * a + u * b = 0) :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) ≤ errG g 1 := by
  have hne : (C a + C (a + b) * X : E2[X]) ≠ 0 := by
    intro he
    have h0 : a = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    refine hab ⟨h0, ?_⟩
    have := congrArg (AddMonoidAlgebra.coeff · 1) he
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, if_false,
      coeff_zero] at this
    rw [h0, zero_add, mul_one] at this
    simpa using this
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hne (q := 0) (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      (by simp))
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_zero]
  have := hP _ hc.2
  linear_combination this

theorem sum_eq_mul_ite (ρ : List E2) {N : ℕ} (x : E2) :
    ∑ k ∈ range (2 ^ N), eqAtF ρ k * (if k = 0 then x else 0) = eqAtF ρ 0 * x := by
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by rw [if_neg hk, mul_zero])
    (fun h0 ↦ absurd (Finset.mem_range.2 (Nat.two_pow_pos N)) h0), if_pos rfl]

theorem oLow_getD (u : E2) (dd : List E2) {m : ℕ} (hm : m < 4) :
    (oLow u dd).getD m 0 = (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0 := by
  simp [oLow, List.getD_eq_getElem?_getD, hm]

/-- **The draw `u`** escapes at `errG g 1` from a candidate not alive after `ρ`. -/
theorem aliveU_escape {N g : ℕ} (hg : g ≤ 64) (stk : β → Stack) (h : Digest) (R : β → Prop)
    (δ : List K) {ρ : List E2} (hρ : ρ.length = N) (dd : List E2) (q : β)
    (hq : ¬ AliveR (N + 1) stk h R δ ρ q) :
    avgE (fun c ↦ indE (powOK g c ∧ AliveU (N + 1) stk h R δ ρ dd (e2OfE c) q)) ≤ errG g 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG g 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  by_cases hW : WireOk (N + 1) (stk q) δ ρ dd ∧ RootOk (N + 1) (stk q) h ∧ R q
  swap
  · exact zero_bound _ fun c hc ↦ hW ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩
  obtain ⟨⟨hWL, hWR⟩, hroot, hR⟩ := hW
  have hN : N + 1 - 1 = N := by omega
  have : ¬ ∀ t ∈ wTabs (N + 1) (stk q) δ, ZeroOnF t ρ N := fun hz ↦
    hq ⟨by rw [hρ]; omega, by rwa [hN], hroot, hR⟩
  push_neg at this
  obtain ⟨t, ht, hnz⟩ := this
  rw [zeroOnF_full _ hρ] at hnz
  set Q := stk q
  rcases mem_wTabs ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · -- (W) left
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * m))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabL (N + 1) Q δ m k =
        S + D0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      simp only [tabL, mul_add, Finset.sum_add_distrib, sum_eq_mul_ite, S, D0]
    have hS : S = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      rw [← hWL m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; linear_combination hab.1 + eqAtF ρ 0 * kF (δ.getD m 0) * h2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
  · -- (W) right
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * (4 + m)))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabR (N + 1) Q m k = S + D1 := by
      simp only [tabR, mul_add, Finset.sum_add_distrib, S, D1]
    have hS : S = dd.getD (4 + m) 0 := by
      rw [← hWR m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; exact hab.2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2

end Lvm6.K

end ScopeLvm6KFront

section ScopeLvm6VTwL
-- New for lvm6 (WP-V1b): the fast twin of K1's Keccak layer (`layer6`, K0's normalized layer without the separator)
-- and of the twelve layers. The claim's weights stay symbolic (`WRep.tro A ℓ` = `T(A ⊗ ℓ)`): the tail's dot product is
-- season 1's correlation form (`weightedCF`), the round constants' sum `rcOuterF`; nothing of size 1600 is built.


/-!
# Fast twins: the Keccak layers

* `iotaG` (`iotaSF` with the weights' round-constant sums as a function; `iotaSF_eq`, `map_iotaG`), `map_projectedF`.
* `LClaim` (a claim with `WRep` weights), `LClaim.dec`.
* `fPackRoundsN`, `tw_packRoundsN`; **`fLayer`**, **`tw_layer6`**; **`fLayers`**, **`tw_layers6`**.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

section

variable {F : Type} [Field F]

/-- `iotaSF` with the weights' round-constant sum as a function `rc`. -/
def iotaG (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop (logSteps - 4))
  sumF ((List.range sh.segments).map fun segment ↦
    segments.getD segment 0 * rc (keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0))

theorem iotaSF_eq (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim F) :
    iotaSF sh logSteps step claim = iotaG sh logSteps step claim.point (rcRefF claim.weights) := rfl

end

end Lvm.E2V

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

section Map

variable {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')

theorem map_iotaGT (step : ℕ) (rc : UInt64 → F) :
    φ (Lvm6.K.iotaGT step rc) = Lvm6.K.iotaGT step (fun x => φ (rc x)) := rfl

theorem map_iotaG (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaG sh logSteps step point rc) = iotaG sh logSteps step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaG, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

theorem map_projectedF (c : KClaim F) (c' : KClaim F') (h : c'.mu = c.mu.map φ) (product : List F) :
    φ (projectedF c product) = projectedF c' (product.map φ) := by
  simp only [projectedF, h, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, List.map_filterMap,
    List.zip_map_left, List.filterMap_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  congr 2
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨m, mask⟩ := x
  by_cases hb : mask.testBit k = true <;> simp [hb, Prod.map]

end Map

theorem map_laneWA (eqL : Array FE2) (beta : FE2) :
    (laneWA eqL beta).map FE2.toE2 = laneWA (eqL.map FE2.toE2) (FE2.toE2 beta) := by
  simp only [laneWA, Array.map_map, Function.comp_def, ← coe_tE, arr_getD_map, map_add, map_mul]

/-! ## Claims with symbolic weights -/

/-- A Keccak claim in the word field with symbolic weights. -/
structure LClaim where
  value : FE2
  mu : List FE2
  point : List FE2
  W : WRep

/-- Its value in `E2`. -/
def LClaim.dec (c : LClaim) : KClaim E2 :=
  ⟨FE2.toE2 c.value, c.mu.map FE2.toE2, c.point.map FE2.toE2, c.W.dec⟩

/-! ## The pack rounds -/

/-- Fast `packRoundsN g`. -/
def fPackRoundsN (g : ℕ) : List FE2 → FE2 → VF (FE2 × List FE2)
  | [], value => VF.pure (value, [])
  | r :: rs, value => VF.bind (fRoundPoly 3 value (some r)) fun msg => VF.bind (fE2Sample g) fun c =>
      VF.bind (fPackRoundsN g rs (polyEvalF msg c)) fun res => VF.pure (res.1, c :: res.2)

/-- The decoding of the pack rounds' value. -/
def pkD (r : FE2 × List FE2) : E2 × List E2 := (FE2.toE2 r.1, r.2.map FE2.toE2)

theorem tw_packRoundsN (g : ℕ) : ∀ (rs : List FE2) (value : FE2),
    TwinF pkD (Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (FE2.toE2 value)) (fPackRoundsN g rs value)
  | [], _ => tw_pure rfl
  | r :: rs, value =>
    tw_bind (f := fun msg => e2Sample g >>= fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2)
        (polyEvalF msg c) >>= fun res => pure (res.1, c :: res.2))
      (tw_roundPoly 3 value (some r)) fun msg =>
      tw_bind (f := fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (polyEvalF (msg.map FE2.toE2) c) >>=
          fun res => pure (res.1, c :: res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact tw_bind (tw_packRoundsN g rs _) fun res => tw_pure rfl

/-! ## One layer (zero-midstate `16:1` packed RMFE `D = 24, S = 1`, `Shape.tape`) -/

/-- The fast layer's tail: `t`, the check, `β`, the next claim (weights `T(eqZ ⊗ laneWA eqL β)`). -/
def fLayerTail (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

/-- **The fast zero-midstate `16:1` RMFE layer** (`layer6 κ step`, `Shape.tape`). -/
def fLayer (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

theorem tw_layerTail (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (Lvm6.KPack.layerTailE2N c.dec (FE2.toE2 s) (point.map FE2.toE2) (scD lv))
      (fLayerTail c s point lv) := by
  unfold Lvm6.KPack.layerTailE2N
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_sumF, map_getD, map_instWeightsF, map_eqKernelAF, LClaim.dec,
      scD, List.map_take, List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_instWeightsF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

theorem tw_layer6 (κ step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6 κ step c.dec) (fLayer κ step c) := by
  unfold Lvm6.K.layer6
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF Shape.tape κ step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
    exact tw_layerTail c s vp.2 lv hlv

/-! ## The layers -/

/-- **The fast layers** `steps`, in order. -/
def fLayers (κ : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayer κ step c) fun c' => fLayers κ steps c'

theorem tw_layers6 (κ : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6 κ steps c.dec) (fLayers κ steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6 κ step c) fun c' => tw_layers6 κ steps c'

end Lvm6.V

end ScopeLvm6VTwL

section ScopeLvm6VTwTPhi
-- New for lvm6 (WP-TWT): the fast `Φ_Q` at 43 variables (A23's accumulator check, Y1's `PhiQFE`). The entries are
-- grouped once into runs of equal low index (`o + 4x`); per evaluation the equality weights come off split tables,
-- the high part (`y`) once per distinct word, the low part once per run.



/-!
# The fast `Φ_Q`

`Φ_Q(pt) = Σ_e c_e·eq(pt, idx_e)` with `idx_e = o + 4·(x + 2^20·y)` (Y1's `PhiQFE`, 43 variables). Split the point
at 22 coordinates: `eq(pt, idx) = eq(pt_{<22}, lo)·eq(pt_{≥22}, hi)` with `lo = idx mod 2^22`, `hi = idx / 2^22`.

* `SEq`, `mkSEq`, `SEq.at`: `eq(ρ, i)` from the tables of the low 11 and the high coordinates (`mkSEq_at`).
* `PhiTab`: the entries as runs of equal `lo` (`mkRuns`, kept in order: `flat_mkRuns`), each item with its `hi` and
  the rank of `hi` among the distinct words (`ys`); the rank is checked when it is read, so it needs no proof.
* `phiEval tab a b`: `Σ_runs eq(a, lo)·Σ_items c·eq(b, hi)`, `eq(b, ·)` once per distinct word (`phiEval_eq`).
* **`phiFast tab pt`**, **`phiFast_eq`**: `phiFast (mkPhiTab (entsE Q lay)) pt = PhiQFE Q lay pt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Split equality tables -/

section Gen

variable {F : Type} [Field F] [Algebra K F]

/-- The split tables of a point: whether it has 11 coordinates, `2^|ρ|`, the low and the high table. -/
structure SEq (F : Type) where
  ok : Bool
  bound : ℕ
  lo : Array F
  hi : Array F

/-- The split tables of `ρ`. -/
def mkSEq (ρ : List F) : SEq F :=
  ⟨decide (11 ≤ ρ.length), 2 ^ ρ.length, eqKernelAF (ρ.take 11), eqKernelAF (ρ.drop 11)⟩

/-- `eq(ρ, i)` off the tables (`eqAtF` past them). -/
@[inline] def SEq.at (s : SEq F) (ρ : List F) (i : ℕ) : F :=
  if s.ok && decide (i < s.bound) then s.lo.getD (i % 2048) 0 * s.hi.getD (i / 2048) 0 else eqAtF ρ i

theorem mkSEq_at (ρ : List F) (i : ℕ) : (mkSEq ρ).at ρ i = eqAtF ρ i := by
  unfold SEq.at mkSEq
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h11, hi⟩ := h
    have ht : (ρ.take 11).length = 11 := by simp [h11]
    have hd : (ρ.drop 11).length = ρ.length - 11 := by simp
    have hp : 2 ^ ρ.length = 2048 * 2 ^ (ρ.length - 11) := by
      rw [show (2048 : ℕ) = 2 ^ 11 from rfl, ← pow_add]; congr 1; omega
    rw [eqKernelAF_getD, eqKernelAF_getD, ht, hd, if_pos (by rw [show (2:ℕ) ^ 11 = 2048 from rfl]; omega),
      if_pos (by rw [hp] at hi; exact Nat.div_lt_of_lt_mul hi)]
    conv_rhs => rw [← List.take_append_drop 11 ρ]
    rw [eqAtF_append, ht, show (2:ℕ) ^ 11 = 2048 from rfl, eqAtF_mod (ρ.take 11) i, ht,
      show (2:ℕ) ^ 11 = 2048 from rfl]
  · rfl

end Gen

/-! ## Sums -/

section Sums

variable {α : Type}

theorem foldl_add_eq {F : Type} [AddCommMonoid F] (g : α → F) :
    ∀ (l : List α) (acc : F), l.foldl (fun s x => s + g x) acc = acc + (l.map g).sum
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, foldl_add_eq g l, List.map_cons, List.sum_cons, add_assoc]

theorem foldr_add_eq {F : Type} [AddCommMonoid F] (g : α → F) :
    ∀ l : List α, l.foldr (fun x s => g x + s) 0 = (l.map g).sum
  | [] => rfl
  | x :: l => by rw [List.foldr_cons, foldr_add_eq g l, List.map_cons, List.sum_cons]

end Sums

/-! ## The table -/

/-- An item of a run: the coefficient, the high index, its rank among the distinct high indices. -/
structure PItem where
  c : FE2
  hi : ℕ
  k : ℕ

/-- A run of entries with the same low index. -/
structure PRun where
  lo : ℕ
  items : Array PItem

/-- **The table of `Φ_Q`**: the entries (for the short-point fallback), the distinct high indices, the runs. -/
structure PhiTab where
  es : List EntT
  ys : Array ℕ
  runs : Array PRun

/-- The table's entries as `(c, lo, hi)`. -/
def PhiTab.ents (tab : PhiTab) : List (FE2 × ℕ × ℕ) :=
  tab.runs.toList.flatMap fun r => r.items.toList.map fun it => (it.c, r.lo, it.hi)

/-- An entry's key: `(c, idx mod 2^22, idx / 2^22)`. -/
def keyOf (e : EntT) : FE2 × ℕ × ℕ := (e.c, Lvm6.Ty.EntT.idxE e % 2 ^ 22, Lvm6.Ty.EntT.idxE e / 2 ^ 22)

/-- Consecutive keys with the same `lo` as one run (the order kept). -/
def mkRuns : List (FE2 × ℕ × ℕ) → List (ℕ × List (FE2 × ℕ))
  | [] => []
  | (c, lo, hi) :: rest =>
    match mkRuns rest with
    | (lo', items) :: rs => if lo' = lo then (lo, (c, hi) :: items) :: rs else (lo, [(c, hi)]) :: (lo', items) :: rs
    | [] => [(lo, [(c, hi)])]

/-- The runs read back as keys. -/
def flatRuns (rs : List (ℕ × List (FE2 × ℕ))) : List (FE2 × ℕ × ℕ) :=
  rs.flatMap fun r => r.2.map fun ch => (ch.1, r.1, ch.2)

theorem flat_mkRuns : ∀ l : List (FE2 × ℕ × ℕ), flatRuns (mkRuns l) = l
  | [] => rfl
  | (c, lo, hi) :: rest => by
    have ih := flat_mkRuns rest
    unfold mkRuns
    split
    · rename_i lo' items rs h
      rw [h] at ih
      split
      · rename_i he
        subst he
        simp only [flatRuns, List.flatMap_cons, List.map_cons, List.cons_append] at ih ⊢
        rw [ih]
      · simp only [flatRuns, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append] at ih ⊢
        rw [ih]
    · rename_i h
      rw [h] at ih
      simp only [flatRuns, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil] at ih ⊢
      rw [← ih]

/-- The distinct high indices in order of appearance, with their ranks. -/
def rankYs (ks : List (FE2 × ℕ × ℕ)) : Array ℕ × Std.HashMap ℕ ℕ :=
  ks.foldl (fun st k => if st.2.contains k.2.2 then st else (st.1.push k.2.2, st.2.insert k.2.2 st.1.size))
    (#[], {})

/-- **The table of a list of entries.** -/
def mkPhiTab (es : List EntT) : PhiTab :=
  let ks := es.map keyOf
  let yr := rankYs ks
  ⟨es, yr.1, ((mkRuns ks).map fun r =>
    (⟨r.1, (r.2.map fun ch => (⟨ch.1, ch.2, yr.2.getD ch.2 0⟩ : PItem)).toArray⟩ : PRun)).toArray⟩

theorem ents_mkPhiTab (es : List EntT) : (mkPhiTab es).ents = es.map keyOf := by
  rw [← flat_mkRuns (es.map keyOf)]
  simp only [mkPhiTab, PhiTab.ents, flatRuns, List.toList_toArray, List.flatMap_map, List.map_map]
  try rfl

/-! ## The evaluation -/

/-- `c·v`, with `1·v = v` read off. -/
@[inline] def cmul (c v : FE2) : FE2 := if c = 1 then v else c * v

theorem cmul_eq (c v : FE2) : cmul c v = c * v := by
  unfold cmul; split
  · rename_i h; rw [h, one_mul]
  · rfl

/-- `eq(b, hi)` of an item: the precomputed value when the rank is right. -/
@[inline] def yAt (ys : Array ℕ) (yv : Array FE2) (sb : SEq FE2) (b : List FE2) (it : PItem) : FE2 :=
  match ys[it.k]?, yv[it.k]? with
  | some y, some v => if y = it.hi then v else sb.at b it.hi
  | _, _ => sb.at b it.hi

theorem yAt_eq (ys : Array ℕ) (b : List FE2) (it : PItem) :
    yAt ys (ys.map fun y => (mkSEq b).at b y) (mkSEq b) b it = eqAtF b it.hi := by
  unfold yAt
  rw [Array.getElem?_map]
  cases h : ys[it.k]? with
  | none => simp only [Option.map_none]; exact mkSEq_at b it.hi
  | some y =>
    simp only [Option.map_some]
    split_ifs with hy
    · rw [hy, mkSEq_at]
    · exact mkSEq_at b it.hi

/-- **`Σ_runs eq(a, lo)·Σ_items c·eq(b, hi)`** off the split tables. -/
def phiEval (tab : PhiTab) (a b : List FE2) : FE2 :=
  let sa := mkSEq a
  let sb := mkSEq b
  let yv := tab.ys.map fun y => sb.at b y
  tab.runs.foldl (fun acc r =>
    acc + sa.at a r.lo * r.items.foldl (fun s it => s + cmul it.c (yAt tab.ys yv sb b it)) 0) 0

theorem phiEval_eq (tab : PhiTab) (a b : List FE2) :
    phiEval tab a b = (tab.ents.map fun x => x.1 * (eqAtF a x.2.1 * eqAtF b x.2.2)).sum := by
  unfold phiEval PhiTab.ents
  simp only [yAt_eq]
  simp only [mkSEq_at, ← Array.foldl_toList, foldl_add_eq, zero_add, cmul_eq]
  generalize tab.runs.toList = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun it _ => ?_
    simp only [Function.comp_apply]
    ring

/-- `eqWT` is `eqAtF` at `FE2`. -/
theorem eqWT_eq : ∀ (pt : List FE2) (w : ℕ), eqWT pt w = eqAtF pt w
  | [], _ => rfl
  | r :: rs, w => by rw [eqWT, Lvm.E2V.eqAtF, eqWT_eq rs]

/-- **The fast `Φ_Q`**: split at 22 coordinates; a shorter point by the entries. -/
def phiFast (tab : PhiTab) (pt : List FE2) : FE2 :=
  if 22 ≤ pt.length then phiEval tab (pt.take 22) (pt.drop 22)
  else tab.es.foldr (fun e acc => e.c * eqWT pt (Lvm6.Ty.EntT.idxE e) + acc) 0

theorem phiFast_ents (es : List EntT) (pt : List FE2) :
    phiFast (mkPhiTab es) pt = es.foldr (fun e acc => e.c * eqWT pt (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  unfold phiFast
  split
  · rename_i h
    rw [phiEval_eq, ents_mkPhiTab, foldr_add_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    have ht : (pt.take 22).length = 22 := by simp [h]
    simp only [Function.comp_apply, keyOf, eqWT_eq]
    conv_rhs => rw [← List.take_append_drop 22 pt]
    rw [eqAtF_append, ht, eqAtF_mod (pt.take 22) (Lvm6.Ty.EntT.idxE e), ht]
  · simp only [mkPhiTab]

/-- **`Φ_Q` off its table.** -/
theorem phiFast_eq (Q : Program) (lay : Lay) (pt : List FE2) :
    phiFast (mkPhiTab (Lvm6.Ty.entsE Q lay)) pt = Lvm6.Ty.PhiQFE Q lay pt :=
  phiFast_ents _ pt

end Lvm6.V

end ScopeLvm6VTwTPhi

section ScopeLvm6KMultiHead
-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak reduction head (`kHead6Multi`)
-- in the doom calculus. Start group `G(4) D(7)` (3 segment + 5 lane coords), committed middle-states scalar
-- `c_st`, 3 unpacked layers, and the 8-round middle-state opening on committed slots `25 * (m + 1) + l`.



set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`8 × 25` in a `2^8` cube) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- Segment 7's 3-round output matches the claimed output lanes at `inst`. -/
def outClaimsTrueMidB (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I 7 3 x) l) = output.getD l 0

/-- Each segment `m < 7`'s 3-round output agrees with segment `m + 1`'s committed input at `inst`. -/
def midAgreeB (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 7, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` equals the segment-and-lane-weighted sum of committed middle states `I 1 .. I 7`. -/
def OpenTrueB (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 7, eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- The 200 segment-output mismatches, indexed by `u = m + 8 * l` (`m < 8, l < 25`) in `2^8`. -/
def startDeltaB (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u / 8 < 25 then
    stepMleK h inst (fun x ↦ laneWord (segStateB I (u % 8) 3 x) (u / 8)) +
      (if u % 8 = 7 then output.getD (u / 8) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 8 + 1) x) (u / 8)))
  else 0

theorem claims_of_zeroOnB (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB h I inst output) [] 8) :
    outClaimsTrueMidB h I inst output ∧ midAgreeB h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (7 + 8 * l) (by omega)
    have e1 : (7 + 8 * l) / 8 = l := by omega
    have e2 : (7 + 8 * l) % 8 = 7 := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_pos rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 8 * l) (by omega)
    have e1 : (m + 8 * l) / 8 = l := by omega
    have e2 : (m + 8 * l) % 8 = m := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_neg (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstB (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List F}
    (hi : inst.length = h) (hs : segment.length = 3) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : F)
    (hopen : OpenTrueB h I inst segment lanesPt committed)
    (htrue : ClaimTrueB (statesOfB I 0) h
      (firstClaimB inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ lanesPt) 8 := by
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueB, firstClaimB_sum h I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD 7 0 = eqAtF segment 7 := by
    rw [eqKernelF_getD, hs]; simp
  change committed + (eqKernelF segment).getD 7 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 8), eqAtF (segment ++ lanesPt) w *
        startDeltaB h I inst output w =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 32, eqAtF lanesPt l *
        startDeltaB h I inst output (8 * l + m) := by
    rw [show 2 ^ 8 = 32 * 8 from rfl, sum_range_mulK 32 8, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (8 * l + m) / 8 = l := by omega
    rw [eqAtF_append, hs, eqAtF_mod segment, hs, show (2 : ℕ) ^ 3 = 8 from rfl, e1,
      show (8 * l + m) % 8 = m by omega]
    ring
  have hzero : ∀ m < 8, ∑ x ∈ range 7, eqAtF lanesPt (25 + x) *
      startDeltaB h I inst output (8 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDeltaB, if_neg (by omega), mul_zero]
  have hm_lt : ∀ m < 7, ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + m) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l) := by
    intro m hm
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero m (by omega), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (8 * l + m) / 8 = l by omega, show (8 * l + m) % 8 = m by omega,
      if_pos hl'', if_neg (by omega), mul_add]
  have hm7 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + 7) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I 7 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 7 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (8 * l + 7) / 8 = l by omega, show (8 * l + 7) % 8 = 7 by omega,
      if_pos hl'', if_pos rfl, mul_add]
  have hsum7 : ∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + m) =
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l)) +
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 7), hsum7, hm7]
  rw [Finset.sum_range_succ (n := 7)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * (eqAtF segment 7 *
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 + committed)

end StartB

/-! ## The 8-slot-bit middle-state opening (`25 ≤ o < 200`) -/

/-- Closed-form middle-state weight at slot point `ϱ`:
`Σ_{m < 7} eq(rseg, m) · Σ_{l < 25} eq(ϱ, 25*(m+1) + l) · eq(rlane, l)`. -/
def midWtB (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

/-- Slice-0 weight of slot `o < 256` for the 7 committed middle states (`25 ≤ o < 200`). -/
def wmFB (rseg rlane : List E2) (o : ℕ) : E2 :=
  if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * eqAtF rlane (o % 25) else 0

/-- Middle-state weights extended over the 8 slot bits. -/
def WmFB (rseg rlane pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * wmFB rseg rlane o

/-- Table slots at `inst`, extended over the 8 slot bits. -/
def QmFB (h : ℕ) (col : ℕ → K) (inst pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * stepMleK h inst (fun x ↦ col (x + 2 ^ h * o))

/-- The 8-round middle-state opening sumcheck family. -/
def FmFB (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmFB rseg rlane pt * QmFB h col inst pt) 8 acc

theorem FmFB_plain {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmFB h (col q) inst rseg rlane acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ WmFB rseg rlane pt * QmFB h (col q) inst pt) 8
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- Summing over the 256 slots a function supported on `[25, 200)`. -/
theorem sum_mid_slotsB (f : ℕ → E2) :
    ∑ o ∈ range (2 ^ 8), (if 25 ≤ o ∧ o < 200 then f o else 0) =
      ∑ m ∈ range 7, ∑ l ∈ range 25, f (25 * (m + 1) + l) := by
  rw [show 2 ^ 8 = 25 + (7 * 25 + 56) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range 25, (if 25 ≤ o ∧ o < 200 then f o else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by rw [if_neg (by have := Finset.mem_range.1 ho; omega)]
  have h3 : ∑ o ∈ range 56, (if 25 ≤ 25 + (7 * 25 + o) ∧ 25 + (7 * 25 + o) < 200 then
      f (25 + (7 * 25 + o)) else 0) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [if_neg (by omega)]
  rw [h1, h3, zero_add, add_zero, sum_range_mulK 7 25]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  rw [if_pos (by omega), show 25 + (25 * m + l) = 25 * (m + 1) + l by omega]

theorem FmFB_nil (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmFB h col inst rseg rlane [] =
      ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), WmFB rseg rlane (bitsF u 8) * QmFB h col inst (bitsF u 8) =
      (if 25 ≤ u ∧ u < 200 then eqAtF rseg (u / 25 - 1) * eqAtF rlane (u % 25) *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) else 0) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [WmFB, QmFB, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', wmFB]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]
  ring

theorem WmFB_eq (rseg rlane pt : List E2) : WmFB rseg rlane pt = midWtB rseg rlane pt := by
  rw [WmFB, midWtB]
  have h : ∀ o, eqAtF pt o * wmFB rseg rlane o =
      if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * (eqAtF pt o * eqAtF rlane (o % 25)) else 0 := by
    intro o; rw [wmFB]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun o _ ↦ h o, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]

theorem QmFB_full {h : ℕ} (col : ℕ → K) {inst pt : List E2} (ha : inst.length = h)
    (hpt : pt.length = 8) : QmFB h col inst pt = stepMleK (h + 8) (inst ++ pt) col := by
  rw [stepMleK, ← hpt, col_splitF ha, QmFB, hpt]
  rfl

/-! ## The unpacked multi-segment head program and doom-calculus spec -/

/-- Unpacked multi-segment (`D = 3, S = 8`) reduction head: `G(4) D(7)` -> `(rseg, rlane)`, `c_st`,
3 unpacked layers, 8 slot rounds, `c_out`, check with `midWtB`. -/
def kHead6Multi (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6Multi h (List.range 3)
    (firstClaimB inst (sl.take 3) (sl.drop 3) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

def kHead6MultiFlat (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi h (List.range' 0 (2 + 1))
    (firstClaimB inst (sl.take 3) (sl.drop 3) output (e2OfE c)) >>= fun claim ↦
  sumcheckE2 gC2 (e2OfE c) 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, e2OfE c, claim, om.1, cout⟩

theorem kHead6Multi_flat (h : ℕ) (inst output : List E2) :
    kHead6Multi h inst output = kHead6MultiFlat h inst output := by
  have heq : List.range 3 = List.range' 0 (2 + 1) := by rw [List.range_eq_range']
  simp only [kHead6Multi, kHead6MultiFlat, heq]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostB (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 8 ∧ ClaimShapeB h out.claim ∧ out.ϱm.length = 8 ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h out.claim ∧
      stepMleK (h + 8) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- Unpacked multi-segment head spec (`kHead6Multi`). -/
noncomputable def headSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (h : ℕ)
    (hI : ∀ q m, m < 7 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst output : List E2} (hi : inst.length = h) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHead6Multi h inst output)
      (Doomed C (fun q ↦ outClaimsTrueMidB h (I q) inst output ∧
        midAgreeB h (I q) inst ∧ R q))
      (HeadPostB (C := C) h I col R inst) εS 0 T :=
  Spec.congr (kHead6Multi_flat h inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDeltaB h (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 7 (ZeroAliveF δ R 8) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 8 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnB h (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = 8 then
    have hs : (sl.take 3).length = 3 := by simp [hsl]
    have hl : (sl.drop 3).length = 5 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ ZeroAliveF δ R 8 sl q) zero_le).mono (fun _ hd ↦ hd.2)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti (T := 0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 3) (sl.drop 3) (e2OfE c) ∧ R q)
        I h errG_c2' 2 0 rfl _ (firstClaimB_shape (e2OfE c) hi hs)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨hsl.le, by
          have := zeroOn_of_firstB h (I q) hi hs hl ho _ hop hct
          rwa [List.take_append_drop] at this, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeB h claim then
      let R' : β → Prop := fun q ↦ ClaimTrueB (statesOfB (I q) 3) h claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R' (FmFB_plain h col inst (sl.take 3) (sl.drop 3))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] (e2OfE c)
          (by simp)).mono
        (fun _ (hd : ClaimShapeB h claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 7, ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            rw [OpenTrueB, hv, FmFB_nil]
            exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm), hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = 8 then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmFB h (col q) inst (sl.take 3) (sl.drop 3)
            ([] ++ om.1) ∧ R' q))
          (Post := fun _ hh ↦ Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h claim ∧
            stepMleK (h + 8) (inst ++ om.1) (col q) = cout ∧ R q) hh)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmFB, cubeSumF_full _ hom, ← hcheck, WmFB_eq,
              QmFB_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostB (C := C) h I col R inst)
          (⟨sl, e2OfE c, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-! ## The unpacked multi-segment sponge programs -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 8`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Unpacked multi-segment sponge input end (`8` plain slot rounds, 64 slices). -/
def spongeEnd6Multi (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (∑ z ∈ range 64,
    spWtB (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked multi-segment sponge core (`D = 3, S = 8`, `packBits = 0`). -/
def spongeCore6Multi (h : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi h inst output >>= fun hd ↦ spongeEnd6Multi h hd.claim >>= fun en ↦ pure (hd, en)

/-- Unpacked multi-segment sponge caller (`h` instance coords, 25 scalars, `D = 3, S = 8` core). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6Multi h r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6Multi_eq (m : ℕ) :
    spCaller6Multi (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6Multi (m + 1) r v >>= fun res ↦ pure (r, v, res)) := rfl

end Lvm6.KB

end ScopeLvm6KMultiHead

section ScopeLvm6KTreeSpec
-- New for lvm6 (Strike 2B): T2 `treeSpec` — zero-midstate tree batch (`D = 24, S = 1`, `M = κ + 4`)
-- assembled from `Lvm6KFront`, `headSpec`, and `treeEndSpec`.




set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- `n + 1` `K` words keep doom; lead `0`. -/
noncomputable def kReadsSpec (hst : Stable C) (A : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    (n : ℕ) → Spec (kReads (n + 1)) (Doomed C A) (fun xs h ↦ xs.length = n + 1 ∧ Doomed C A h) εS 0 T
  | 0 => (doomRead hst A hT).bind' fun x ↦
      (Spec.ret (Post := fun xs h ↦ xs = [] ∧ Doomed C A h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (doomRead (T := 0) hst A zero_le).bind' fun x ↦
      ((kReadsSpec hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind'
        fun xs ↦ (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The wiring point's group fits `εS` for `κ ≤ 26`. -/
theorem grp_rho {c : ℕ} (hc : c ≤ 25) : grpEps 1 c 5 ≤ epsS := by
  unfold grpEps epsS
  have : (c : ℚ) ≤ 25 := by exact_mod_cast hc
  calc (1 : ℚ) * c / 2 ^ (128 + 5) ≤ 1 * 25 / 2 ^ (128 + 5) := by gcongr
    _ ≤ 25 / 2 ^ 133 := by norm_num

/-- `treeProg (P + 5)` with the arithmetic done. -/
def treeProgFlat (P : ℕ) : VerifierProgram TreeOut :=
  kReads (3 + 1) >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads (7 + 1) >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads (20 + 1) >>= fun o' ↦
  kHead6 (P + 5) (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 (P + 5) hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

theorem treeProg_flat (P : ℕ) : treeProg (P + 5) = treeProgFlat P := by
  simp only [treeProg, treeProgFlat, show P + 5 - 2 = P + 3 by omega]

theorem oLow_append_getD (u : E2) (dd o' : List E2) {m : ℕ} (hm : m < 4) :
    (oLow u dd ++ o').getD m 0 = (oLow u dd).getD m 0 := by
  rw [List.getD_append _ _ _ _ (by simp [oLow, hm])]

theorem treeCols_inv {N : ℕ} {Q : Stack} {h : Digest} {out : TreeOut}
    (hc : ∀ c ∈ treeCols (N + 1) h out, ColTrue (N + 1 + 4) Q c) :
    WireOk (N + 1) Q out.δ out.ρ out.dd ∧ RootOk (N + 1) Q h := by
  have hL : ∀ m < 4, stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF m 3 ++ [0]) Q =
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0) := fun m hm ↦
    (hc (out.ρ ++ [0] ++ bitsF m 3 ++ [0], out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))).2
  have hR : ∀ m < 4, stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q = out.dd.getD (4 + m) 0 :=
    fun m hm ↦ (hc (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0], out.dd.getD (4 + m) 0)
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))).2
  have hB : ∀ m < 4, stepMleK (N + 1 + 4) (bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0] : List E2) Q =
      kF (K.ofLane (dLane h m)) := fun m hm ↦
    (hc ((bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0] : List E2), kF (K.ofLane (dLane h m)))
      (List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))).2
  refine ⟨⟨hL, hR⟩, fun m hm ↦ ?_⟩
  have := hB m hm
  rw [stepMle_boolpt (κ := N + 1) Q (Nat.two_pow_pos _) (by omega), zero_add] at this
  exact kF_inj this

open Classical in
/-- **T2 at `2^(P + 5)` rows (zero-midstate `16:1` RMFE `Shape.tape`, `M = P + 9`).** -/
noncomputable def treeSpecW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) (P : ℕ) (h21 : P ≤ 21) :
    Spec (treeProg (P + 5)) (Doomed C (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q))
      (fun out hist ↦ TreeShape (P + 5) out ∧
        Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist) εS 0 T :=
  Spec.congr (treeProg_flat P).symm <|
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (P + 3)
      (AliveR (P + 5) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N := P + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = P + 4 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR (P + 5) stk h R δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR (P + 5) stk h R δ ρ q)
      (fun u q ↦ AliveU (P + 5) stk h R δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU (P + 5) stk h R δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  let R' : β → Prop := fun q ↦ WireOk (P + 5) (stk q) δ ρ dd ∧ RootOk (P + 5) (stk q) h ∧ R q
  ((headSpec (T := 0) hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
      (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) errG_c2').mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hW, hroot, hR⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := hout m (by omega)
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun hd ↦
  if hhd : hd.lanes.length = 5 ∧ ClaimShapeF P hd.claim then
  ((treeEndSpec hst hcard R' stk P hd.claim hhd.2 hT).mono
    (fun _ hd' ↦ Doomed.mono hd'.2.2 fun q ⟨hct, hR'⟩ ↦ ⟨hct, hR'⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
  (Spec.ret (Post := fun out hist ↦ TreeShape (P + 5) out ∧
      Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist)
    (⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩ : TreeOut)).mono
    (fun _ hd' ↦ ⟨⟨hδ, by simp [hρ], hdd, by simp [oLow, ho'], hhd.1, by simpa using hhd.2, hd'.1,
        hd'.2.1, hd'.2.2.1⟩,
      Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols, hsl⟩, hR⟩ ↦ by
        obtain ⟨hW, hroot⟩ := treeCols_inv (N := P + 4) (out := ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩) hcols
        exact ⟨hsl, hW, hroot, hR⟩⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hhd ⟨hd'.1, hd'.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **T2, `treeSpec`**: the zero-midstate `16:1` RMFE tree batch for `5 ≤ κ ≤ 26` (`P17`: `κ = 18`). -/
theorem treeSpec (κ : ℕ) (h5 : 5 ≤ κ) (h26 : κ ≤ 26) : TreeSpecStmt κ := by
  intro β _ C hst hcard stk h R T hT
  obtain ⟨P, rfl⟩ : ∃ P, κ = P + 5 := ⟨κ - 5, by omega⟩
  exact ⟨treeSpecW hst hcard stk h R hT P (by omega)⟩

/-! ## In WP S's form (`Stmt.treeSpec`) -/

/-- The tree phase in WP S's form for the shapes `treeSpec` covers (`M = logN + 5`,
`4 ≤ logN ≤ 25`; `P17`: `logN = 17, M = 22`). -/
def treeProgS29 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
  else VerifierProgram.fail

/-- **T2 in WP S's form**: `Stmt.treeSpec treeProgS29`. -/
theorem treeSpecS : Stmt.treeSpec treeProgS29 := by
  intro sh x
  by_cases hs : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25
  · simp only [treeProgS29, if_pos hs]
    have hμ : sh.M = sh.logN + 1 + 4 := by omega
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    obtain ⟨S⟩ := treeSpec (sh.logN + 1) (by omega) (by omega) C hst hcard stk x.h R 0 zero_le
    refine ⟨(S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq, hR⟩ ↦
      ⟨treeOkG_treeOkAt sh.logN (stk q) x.h hq, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun out ↦ (Spec.ret (Post := fun o hist ↦
          Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist) (toS (sh.logN + 1) x.h out)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hh, hR⟩ ↦
        ⟨treeClaims_of_holds (by omega) hd.1 x.h (stk q) (hμ ▸ hh), hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  · simp only [treeProgS29, if_neg hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.K

end ScopeLvm6KTreeSpec

section ScopeLvm6VTwH
-- New for lvm6 (WP-V1b): fast twins of K1's reduction head (`kHead6`: the segment and lane point, `c_st`, the first
-- claim, twelve layers, the middle-state opening) and of the tree batch (`treeProg`, §6.2 rows 1–10) and its phase
-- form (`treeProgS`: the column claims as point claims, the slices to ring switching).



/-!
# Fast twins: the reduction head and the tree phase

* `tw_dDraw`, `tw_dDraws`, `tw_gPoint`, `tw_kRead`, `tw_kReads` (`decK`: lane 0 of a read at its offset).
* `firstWArr` (the first claim's weights with the lane kernel and the powers `x^z` tabulated), `fFirst`, `fFirst_dec`.
* **`fKHead6`**, **`tw_kHead6`**; `toKF` (the weights materialized once, after the layers).
* **`fTreeProg`**, **`tw_treeProg`**; `TreeSF` (point claims), **`fTreeProgS`**, **`tw_treeProgS`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

/-! ## Draws, points, words -/

/-- Fast `dDraw`: one answer's lanes 0–1. -/
def fDDraw : VF FE2 := VF.bind fSample fun a => VF.pure (fe2OfAns a)

theorem tw_dDraw : TwinF FE2.toE2 Lvm6.K.dDraw fDDraw := tw_sample fun a => tw_pure (e2OfE_chal a).symm

/-- Fast `dDraws n`. -/
def fDDraws : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fDDraw fun x => VF.bind (fDDraws n) fun xs => VF.pure (x :: xs)

theorem tw_dDraws : ∀ n, TwinF (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      tw_bind (tw_dDraws n) fun xs => tw_pure rfl

/-- Fast `gPoint g n`. -/
def fGPoint (g n : ℕ) : VF (List FE2) :=
  VF.bind (fE2Sample g) fun c => VF.bind (fDDraws n) fun cs => VF.pure (c :: cs)

theorem tw_gPoint (g n : ℕ) : TwinF (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bind (tw_e2Sample g) fun c => tw_bind (tw_dDraws n) fun cs => tw_pure rfl

/-- A read's lane 0 as a `K` word (8 bytes or more: the word at its offset). -/
def decK (π : ByteArray) (o w : ℕ) : K :=
  if 8 ≤ w then FK.toBF64 (kAt π o) else (eOfBytes (((bl π).drop o).take w)).limb 0

theorem decK_eq (π : ByteArray) (o w : ℕ) : decK π o w = (eOfBytes (((bl π).drop o).take w)).limb 0 := by
  unfold decK
  split
  · rw [limb_eOfBytes]
    refine Lvm.VEq.toBF64_kAt_of π o _ fun i hi => ?_
    rw [show 8 * (0 : Fin 3).val = 0 from rfl, List.drop_zero, get!_bl, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  · rfl

/-- Fast `kRead`. -/
def fKRead : VF K := fun π tr => (fRead π tr).map fun r => (decK π r.1.1 r.1.2, r.2)

theorem tw_kRead : TwinF id Lvm6.K.kRead fKRead :=
  twin_map' (R := readR) (fun x => x.limb 0) (fun π ow => decK π ow.1 ow.2) twin_read fun π ow x hR => by
    simp only [readR] at hR
    show decK π ow.1 ow.2 = _
    rw [decK_eq, hR]

/-- Fast `kReads n`. -/
def fKReads : ℕ → VF (List K)
  | 0 => VF.pure []
  | n + 1 => VF.bind fKRead fun x => VF.bind (fKReads n) fun xs => VF.pure (x :: xs)

theorem tw_kReads : ∀ n, TwinF id (Lvm6.K.kReads n) (fKReads n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Lvm6.K.kReads n >>= fun xs => pure (x :: xs)) tw_kRead fun x =>
      tw_bind (tw_kReads n) fun xs => tw_pure rfl

/-! ## The first claim -/

theorem toE2_algebraMap (k : K) : FE2.toE2 (algebraMap K FE2 k) = algebraMap K E2 k := by
  apply QuadraticAlgebra.ext <;> rfl

/-- `x^z = nF (2^z)` for `z < 64`, in the word field. -/
def xsTab : Array FE2 := ((List.range 64).map fun z => (nF (2 ^ z) : FE2)).toArray

theorem xsTab_getD {z : ℕ} (hz : z < 64) : xsTab.getD z 0 = nF (2 ^ z) := by
  simp [xsTab, array_getD_toArrayF, List.getD_eq_getElem?_getD, hz]

/-- The first claim's weights (`firstWeightsF`) with the lane kernel and the powers tabulated. -/
def firstWArr (lp : List FE2) : Array FE2 :=
  let E := eqKernelAF lp
  ((List.range keccakBits).map fun j => E.getD (j / 64) 0 * xsTab.getD (j % 64) 0).toArray

theorem firstWArr_dec (lp : List FE2) :
    (firstWArr lp).toList.map FE2.toE2 = firstWeightsF (lp.map FE2.toE2) := by
  simp only [firstWArr, List.toList_toArray, List.map_map, firstWeightsF]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  simp only [Function.comp_apply]
  rw [xsTab_getD (Nat.mod_lt _ (by norm_num)), toE2_mul', arr_getD_toList, eqKernelAF_toList, toE2_getD,
    ← coe_tE, map_eqKernelF]
  congr 1
  all_goals exact toE2_algebraMap _

/-- The fast zero-midstate `16:1` RMFE first claim (`firstClaimT`). -/
def fFirst (inst lanesPt output : List FE2) : LClaim :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output, eqKernelF (inst.take 4), inst.drop 4, .mat (firstWArr lanesPt)⟩

theorem fFirst_dec (inst lanesPt output : List FE2) :
    (fFirst inst lanesPt output).dec = Lvm6.K.firstClaimT (inst.map FE2.toE2)
      (lanesPt.map FE2.toE2) (output.map FE2.toE2) := by
  simp only [fFirst, LClaim.dec, WRep.dec, Lvm6.K.firstClaimT, firstWArr_dec]
  simp only [← coe_tE, map_dotF, map_eqKernelF, List.map_take, List.map_drop]

/-! ## The reduction head -/

/-- The multi-segment head's output in the word field (`KB.kHead6Multi`). -/
structure HeadOutF where
  sl : List FE2
  cst : FE2
  claim : LClaim
  ϱm : List FE2
  cout : FE2

/-- Its value in `E2`. -/
def HeadOutF.dec (h : HeadOutF) : Lvm6.K.HeadOut :=
  ⟨h.sl.map FE2.toE2, FE2.toE2 h.cst, h.claim.dec, h.ϱm.map FE2.toE2, FE2.toE2 h.cout⟩

/-- The zero-midstate tree head's output in the word field. -/
structure TreeHeadOutF where
  lanes : List FE2
  claim : LClaim

/-- Its value in `E2`. -/
def TreeHeadOutF.dec (h : TreeHeadOutF) : Lvm6.K.TreeHeadOut :=
  ⟨h.lanes.map FE2.toE2, h.claim.dec⟩

/-- **Fast `kHead6 κ inst output` (zero-midstate `16:1` RMFE `D = 24, S = 1`, `Shape.tape`).** -/
def fKHead6 (κ : ℕ) (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  VF.bind (fLayers κ (List.range 24) (fFirst inst lanes output)) fun claim =>
  VF.pure ⟨lanes, claim⟩

theorem toE2_headD (l : List FE2) : FE2.toE2 (l.headD 0) = (l.map FE2.toE2).headD 0 := map_headD tE l

theorem tw_kHead6 (κ : ℕ) (inst output : List FE2) :
    TwinF TreeHeadOutF.dec (Lvm6.K.kHead6 κ (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6 κ inst output) := by
  unfold Lvm6.K.kHead6 fKHead6
  refine tw_bind (tw_gPoint _ _) fun lanes => ?_
  rw [← fFirst_dec]
  exact tw_bind (tw_layers6 _ _ _) fun claim => tw_pure rfl

/-! ## The tree batch -/

/-- The weights materialized (after the layers). -/
def WRep.arr : WRep → Array FE2
  | .mat w => w
  | .tro _ A ℓ _ _ => (linearTransposeF (outerUGF A ℓ)).toArray

/-- A claim with materialized weights. -/
def toKF (c : LClaim) : KClaimF := ⟨c.value, c.mu, c.point, c.W.arr⟩

theorem toKF_dec (c : LClaim) : (toKF c).dec = c.dec := by
  cases c with
  | mk v mu pt W =>
    cases W with
    | mat w => rfl
    | tro pA A ℓ hp hA =>
      simp only [toKF, KClaimF.dec, LClaim.dec, WRep.arr, WRep.dec, List.toList_toArray]
      rw [← coe_tE, map_linearTransposeF, map_outerUGF]

/-- `oLow` in the word field. -/
def oLowF (u : FE2) (dd : List FE2) : List FE2 :=
  (List.range 4).map fun m => (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0

theorem map_oLowF (u : FE2) (dd : List FE2) : (oLowF u dd).map FE2.toE2 = Lvm6.K.oLow (FE2.toE2 u) (dd.map FE2.toE2) := by
  simp only [oLowF, Lvm6.K.oLow, List.map_map, Function.comp_def, ← coe_tE, map_add, map_mul, map_one, map_getD]

/-- The tree batch's output in the word field. -/
structure TreeOutF where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  hd : TreeHeadOutF
  en : EndOutF

/-- Its value in `E2`. -/
def TreeOutF.dec (t : TreeOutF) : Lvm6.K.TreeOut :=
  ⟨t.δ, t.ρ.map FE2.toE2, t.dd.map FE2.toE2, FE2.toE2 t.u, t.o.map FE2.toE2, t.hd.dec, t.en.dec⟩

/-- **Fast `treeProg κ` (zero-midstate `16:1` RMFE `D = 24, S = 1`).** -/
def fTreeProg (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6 κ (u :: ρ) (oLowF u dd ++ o')) fun hd =>
  VF.bind (fTreeEnd6 κ (toKF hd.claim)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', hd, en⟩

theorem tw_treeProg (κ : ℕ) : TwinF TreeOutF.dec (Lvm6.K.treeProg κ) (fTreeProg κ) := by
  unfold Lvm6.K.treeProg
  refine tw_bind (tw_kReads 4) fun δ => tw_bind (tw_gPoint _ _) fun ρ => tw_bind (tw_e2Reads 8) fun dd =>
    tw_bind (tw_e2Sample _) fun u => tw_bind (tw_e2Reads 21) fun o' => ?_
  rw [← List.map_cons, ← map_oLowF, ← List.map_append]
  refine tw_bind (tw_kHead6 _ _ _) fun hd => ?_
  rw [show (TreeHeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_treeEnd6 _ _) fun en => tw_pure rfl

/-! ## The tree phase -/

/-- The tree phase's output in the word field: the slices and the column claims as point claims. -/
structure TreeSF where
  pt : List FE2
  s : List FE2
  cols : List (List FE2 × FE2)

/-- A point claim's value: `(eq(p, ·), v)`. -/
def pcDec (c : List FE2 × FE2) : StackClaim6 := (fun q => eqPt (c.1.map FE2.toE2) q, FE2.toE2 c.2)

/-- Its value in `E2` (WP S's `TreeOut`). -/
def TreeSF.dec (t : TreeSF) : Lvm6.TreeOut :=
  ⟨⟨t.pt.map FE2.toE2, fun z => (t.s.map FE2.toE2).getD z 0⟩, t.cols.map pcDec⟩

/-- `treeColsS` (12 claims: wiring slots `0..7` and root slots `4..7`, zero-midstate `M = κ + 4`). -/
def treeColsF (κ : ℕ) (h : Digest) (out : TreeOutF) : List (List FE2 × FE2) :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3 ++ [0],
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0], out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 3 ++ [0], algebraMap K FE2 (K.ofLane (dLane h m))))

theorem map_bitsF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') :
    ∀ (z m : ℕ), (bitsF z m : List F).map φ = bitsF z m
  | _, 0 => rfl
  | z, m + 1 => by simp only [bitsF, List.map_cons, apply_ite (⇑φ), map_one, map_zero, map_bitsF φ (z / 2) m]

theorem treeColsF_dec (κ : ℕ) (h : Digest) (out : TreeOutF) :
    (treeColsF κ h out).map (fun c => (c.1.map FE2.toE2, FE2.toE2 c.2)) = Lvm6.K.treeColsS κ h out.dec := by
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [treeColsF, Lvm6.K.treeColsS, Lvm6.K.treeCols, TreeOutF.dec, List.map_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, ← coe_tE, map_add, map_mul, map_zero, map_eqAtF, map_getD,
    map_bitsF tE, hA, kF]

/-- `toS` in the word field. -/
def toSF (κ : ℕ) (h : Digest) (out : TreeOutF) : TreeSF := ⟨out.en.pt, out.en.s, treeColsF κ h out⟩

theorem toSF_dec (κ : ℕ) (h : Digest) (out : TreeOutF) : (toSF κ h out).dec = Lvm6.K.toS κ h out.dec := by
  unfold toSF TreeSF.dec Lvm6.K.toS
  rw [← treeColsF_dec, List.map_map]
  rfl

/-- **Fast `treeProgS sh x`.** -/
def fTreeProgS (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN then
    VF.bind (fTreeProg (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem tw_treeProgS (sh : Lvm6.Shape) (x : Lvm6.Hdr) : TwinF TreeSF.dec (Lvm6.K.treeProgS sh x) (fTreeProgS sh x) := by
  unfold Lvm6.K.treeProgS fTreeProgS
  split
  · exact tw_bind (tw_treeProg _) fun out => tw_pure (toSF_dec _ _ _)
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V

end ScopeLvm6VTwH

section ScopeLvm6VTwTCov
-- New for lvm6 (WP-TWT, PHI-decision R1): the cover-form `Φ_Q`. The entries come as twin pairs (word `y` with
-- coefficient `1`, word `y + 1` with `X`); per matrix the pairs are grouped by their slot or by their cell, one
-- product per group, with dense `eq` tables over the used slots and cells. The grouping is a hint: the evaluator
-- equals the sum over its own expansion for every table (`phiCov_eq`), and a start-up check (`covCheck`, a sort and
-- a comparison) makes the expansion a permutation of `entsE` (`phiCov_ents`).


/-!
# The cover-form `Φ_Q`

At a point `pt` of 43 coordinates write `a = pt[0,2)`, `m = pt[2,22)`, `b = pt[22,43) = b₀ :: b'`. For `o < 4` and
`x < 2^20`, `eq(pt, o + 4(x + 2^20 y)) = eq(a, o)·eq(m, x)·eq(b, y)` (`eq3`), and
* an aligned pair (`y = 2c`): `eq(b, 2c) + X·eq(b, 2c+1) = T·eq(b', c)`, `T = (1 + b₀) + X·b₀` (`alPair`);
* an odd pair (`y = 2c+1`): `eq(b, 2c+1) + X·eq(b, 2c+2)`, tabulated per odd cell (`odPair`).

* `Cov`: the used slots, aligned cells and odd cells (tables), per bucket `β < 8` (matrix `β/2`, aligned iff `β`
  odd) the row groups (a slot and its cells) and the cell groups (a cell and its slots), and the other entries.
* `Cov.expand`: the table's entries `(c, idx)`; **`phiCov`**, **`phiCov_eq`**: the sum over `expand`.
* `covCheck`, **`phiCov_ents`**: with the check, `phiCov tab pt = Σ_{e ∈ es} c_e·eq(pt, idx_e)`.
* `mkCov` (a hint, not proved): pairs found on the sorted entries, each bucket grouped by its smaller side.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## The table -/

/-- A member of a group: its index in the other side's table and its key (slot or cell). -/
structure CMem where
  k : ℕ
  v : ℕ

/-- A group: its key (table index and value) and its members. -/
structure CGrp where
  k : ℕ
  v : ℕ
  mem : Array CMem

/-- An entry outside every pair. -/
structure CSgl where
  o : ℕ
  x : ℕ
  c : FE2
  y : ℕ

/-- **The cover table.** -/
structure Cov where
  slots : Array ℕ
  als : Array ℕ
  ods : Array ℕ
  rowsB : Array (Array CGrp)
  colsB : Array (Array CGrp)
  sgl : Array CSgl

/-- `X` in `FE2`. -/
def xF : FE2 := ⟨0, 1⟩

/-- An entry's index on `Φ_Q`'s cube. -/
def idxOf (o x y : ℕ) : ℕ := o + 4 * (x + 2 ^ 20 * y)

/-- The two entries of a pair at slot `x`, cell `c` (aligned: words `2c, 2c+1`; odd: `2c+1, 2c+2`). -/
def pairEnts (o : ℕ) (al : Bool) (x c : ℕ) : List (FE2 × ℕ) :=
  if al then [(1, idxOf o x (2 * c)), (xF, idxOf o x (2 * c + 1))]
  else [(1, idxOf o x (2 * c + 1)), (xF, idxOf o x (2 * c + 2))]

/-- **The table's entries.** -/
def Cov.expand (tab : Cov) : List (FE2 × ℕ) :=
  (List.range 8).flatMap (fun β =>
    (tab.rowsB.getD β #[]).toList.flatMap (fun g => g.mem.toList.flatMap fun m => pairEnts (β / 2) (β % 2 == 1) g.v m.v) ++
    (tab.colsB.getD β #[]).toList.flatMap (fun g => g.mem.toList.flatMap fun m => pairEnts (β / 2) (β % 2 == 1) m.v g.v)) ++
  tab.sgl.toList.map fun s => (s.c, idxOf s.o s.x s.y)

/-- The bounds the factorization needs: every slot below `2^20`, every single's matrix below 4. -/
def Cov.okB (tab : Cov) : Bool :=
  (List.range 8).all (fun β => (tab.rowsB.getD β #[]).toList.all (fun g => decide (g.v < 2 ^ 20)) &&
    (tab.colsB.getD β #[]).toList.all (fun g => g.mem.toList.all fun m => decide (m.v < 2 ^ 20))) &&
  tab.sgl.toList.all fun s => decide (s.o < 4) && decide (s.x < 2 ^ 20)

/-! ## The evaluation -/

/-- A table value by index, checked against its key (`f v` otherwise). -/
@[inline] def lk (keys : Array ℕ) (vals : Array FE2) (f : ℕ → FE2) (k v : ℕ) : FE2 :=
  if h : k < keys.size ∧ k < vals.size then (if keys[k] = v then vals[k] else f v) else f v

theorem lk_eq (keys : Array ℕ) (f : ℕ → FE2) : lk keys (keys.map f) f = fun _ v => f v := by
  funext k v
  unfold lk
  split
  · rename_i h
    split
    · rename_i hv
      rw [Array.getElem_map, hv]
    · rfl
  · rfl

theorem arr_foldl_sum {α : Type} (arr : Array α) (g : α → FE2) :
    arr.foldl (fun s x => s + g x) 0 = (arr.toList.map g).sum := by
  rw [← Array.foldl_toList, foldl_add_eq, zero_add]

/-- `Σ_m vals(m)` over a group's members, read off a checked table, the sum kept in two words. -/
def memT (keys : Array ℕ) (vals : Array FE2) (f : ℕ → FE2) (mem : Array CMem) : FE2 := go 0 0 0
where
  go (i : ℕ) (re im : UInt64) : FE2 :=
    if h : i < mem.size then
      let z := lk keys vals f mem[i].k mem[i].v
      go (i + 1) (re ^^^ z.re.val) (im ^^^ z.im.val)
    else ⟨⟨re⟩, ⟨im⟩⟩
  termination_by mem.size - i

theorem memT_go (keys : Array ℕ) (vals : Array FE2) (f : ℕ → FE2) (mem : Array CMem) :
    ∀ (n i : ℕ) (re im : UInt64), mem.size - i = n →
      memT.go keys vals f mem i re im = ⟨⟨re⟩, ⟨im⟩⟩ + ((mem.toList.drop i).map fun m => lk keys vals f m.k m.v).sum
  | 0, i, re, im, hn => by
    rw [memT.go, dif_neg (by omega), List.drop_eq_nil_of_le (by simp; omega), List.map_nil, List.sum_nil,
      add_zero]
  | n + 1, i, re, im, hn => by
    have hi : i < mem.size := by omega
    rw [memT.go, dif_pos hi, memT_go keys vals f mem n (i + 1) _ _ (by omega),
      List.drop_eq_getElem_cons (i := i) (l := mem.toList) (by simpa using hi), List.map_cons, List.sum_cons,
      ← add_assoc]
    simp only [Array.getElem_toList]
    rfl

theorem memT_eq (keys : Array ℕ) (vals : Array FE2) (f : ℕ → FE2) (mem : Array CMem) :
    memT keys vals f mem = (mem.toList.map fun m => lk keys vals f m.k m.v).sum := by
  rw [memT, memT_go keys vals f mem _ 0 0 0 rfl, List.drop_zero]
  exact zero_add _

/-- A bucket's groups: rows (slot key, word members) and columns (word key, slot members). -/
def grpSum (sk : Array ℕ) (sv : Array FE2) (fs : ℕ → FE2) (wk : Array ℕ) (wv : Array FE2) (fw : ℕ → FE2)
    (rows cols : Array CGrp) : FE2 :=
  rows.foldl (fun s g => s + lk sk sv fs g.k g.v * memT wk wv fw g.mem) 0 +
    cols.foldl (fun s g => s + lk wk wv fw g.k g.v * memT sk sv fs g.mem) 0

/-- The sum over the buckets and the singles, the tables given (computed once by the caller). -/
def covSum (tab : Cov) (a : List FE2) (T : FE2) (fsv fcv fov fy : ℕ → FE2) (SV CV OV : Array FE2) : FE2 :=
  (List.range 8).foldl (fun s β =>
    let al := β % 2 == 1
    let rows := tab.rowsB.getD β #[]
    let cols := tab.colsB.getD β #[]
    let S := if al then grpSum tab.slots SV fsv tab.als CV fcv rows cols
      else grpSum tab.slots SV fsv tab.ods OV fov rows cols
    s + eqAtF a (β / 2) * ((if al then T else 1) * S)) 0 +
    tab.sgl.foldl (fun s e => s + e.c * (eqAtF a e.o * (fsv e.x * fy e.y))) 0

/-- **The cover-form evaluation** at `a`, `m`, `b = b₀ :: b'` (and `b` itself for the odd cells and the singles). -/
def covEval (tab : Cov) (a mid : List FE2) (b0 : FE2) (bt b : List FE2) : FE2 :=
  let sm := mkSEq mid
  let st := mkSEq bt
  let sb := mkSEq b
  let fsv : ℕ → FE2 := fun x => sm.at mid x
  let fcv : ℕ → FE2 := fun c => st.at bt c
  let fov : ℕ → FE2 := fun c => sb.at b (2 * c + 1) + xF * sb.at b (2 * c + 2)
  covSum tab a ((1 + b0) + xF * b0) fsv fcv fov (fun y => sb.at b y) (tab.slots.map fsv) (tab.als.map fcv)
    (tab.ods.map fov)

/-- **The cover-form `Φ_Q`** (by the expansion at a point not of 43 coordinates). -/
def phiCov (tab : Cov) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    covEval tab (pt.take 2) ((pt.drop 2).take 20) ((pt.drop 22).headD 0) (pt.drop 22).tail (pt.drop 22)
  else (tab.expand.map fun e => e.1 * eqAtF pt e.2).sum

/-! ## Correctness -/

section Proof

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → FE2) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem eq3 (pt : List FE2) (hl : pt.length = 43) (o x y : ℕ) (ho : o < 4) (hx : x < 2 ^ 20) :
    eqAtF pt (idxOf o x y) = eqAtF (pt.take 2) o * (eqAtF ((pt.drop 2).take 20) x * eqAtF (pt.drop 22) y) := by
  have h1 : pt = pt.take 2 ++ ((pt.drop 2).take 20 ++ pt.drop 22) := by
    rw [show pt.drop 22 = (pt.drop 2).drop 20 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  have l2 : (pt.take 2).length = 2 := by simp [hl]
  have l20 : ((pt.drop 2).take 20).length = 20 := by simp [hl]
  conv_lhs => rw [h1]
  rw [eqAtF_append, eqAtF_append, l2, l20, eqAtF_mod (pt.take 2), l2, eqAtF_mod ((pt.drop 2).take 20), l20]
  unfold idxOf
  have e1 : (o + 4 * (x + 2 ^ 20 * y)) % 2 ^ 2 = o := by
    rw [show (2 : ℕ) ^ 2 = 4 from rfl]; omega
  have e2 : (o + 4 * (x + 2 ^ 20 * y)) / 2 ^ 2 = x + 2 ^ 20 * y := by
    rw [show (2 : ℕ) ^ 2 = 4 from rfl]; omega
  have e3 : (x + 2 ^ 20 * y) % 2 ^ 20 = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have e4 : (x + 2 ^ 20 * y) / 2 ^ 20 = y := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
  rw [e1, e2, e3, e4]

variable (pt : List FE2) (hl : pt.length = 43)

include hl in
theorem pair_val (b0 : FE2) (bt : List FE2) (hb : pt.drop 22 = b0 :: bt) (o : ℕ) (ho : o < 4) (al : Bool) (x c : ℕ)
    (hx : x < 2 ^ 20) :
    ((pairEnts o al x c).map fun e => e.1 * eqAtF pt e.2).sum =
      eqAtF (pt.take 2) o * ((if al then (1 + b0) + xF * b0 else 1) *
        (eqAtF ((pt.drop 2).take 20) x * (if al then eqAtF bt c else
          eqAtF (pt.drop 22) (2 * c + 1) + xF * eqAtF (pt.drop 22) (2 * c + 2)))) := by
  unfold pairEnts
  cases al
  · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [eq3 pt hl _ _ _ ho hx, eq3 pt hl _ _ _ ho hx]
    ring
  · simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [eq3 pt hl _ _ _ ho hx, eq3 pt hl _ _ _ ho hx, hb, eqAtF_succ, eqAtF_succ, if_neg (by omega),
      if_pos (by omega), show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega]
    ring

end Proof

section Assembly

variable (pt : List FE2) (hl : pt.length = 43) (b0 : FE2) (bt : List FE2) (hb : pt.drop 22 = b0 :: bt)

/-- The word side of a pair (aligned: `eq(b', c)`; odd: the odd cell's value). -/
def wOf (al : Bool) (c : ℕ) : FE2 :=
  if al then eqAtF bt c else eqAtF (pt.drop 22) (2 * c + 1) + xF * eqAtF (pt.drop 22) (2 * c + 2)

include hl hb in
theorem row_val (o : ℕ) (ho : o < 4) (al : Bool) (g : CGrp) (hx : g.v < 2 ^ 20) :
    (g.mem.toList.map fun m => ((pairEnts o al g.v m.v).map fun e => e.1 * eqAtF pt e.2).sum).sum =
      eqAtF (pt.take 2) o * ((if al then (1 + b0) + xF * b0 else 1) *
        (eqAtF ((pt.drop 2).take 20) g.v * (g.mem.toList.map fun m => wOf pt bt al m.v).sum)) := by
  simp only [pair_val pt hl b0 bt hb o ho al _ _ hx, List.sum_map_mul_left]
  rfl

include hl hb in
theorem col_val (o : ℕ) (ho : o < 4) (al : Bool) (g : CGrp) (hx : ∀ m ∈ g.mem.toList, m.v < 2 ^ 20) :
    (g.mem.toList.map fun m => ((pairEnts o al m.v g.v).map fun e => e.1 * eqAtF pt e.2).sum).sum =
      eqAtF (pt.take 2) o * ((if al then (1 + b0) + xF * b0 else 1) *
        (wOf pt bt al g.v * (g.mem.toList.map fun m => eqAtF ((pt.drop 2).take 20) m.v).sum)) := by
  rw [List.map_congr_left fun m hm => pair_val pt hl b0 bt hb o ho al _ _ (hx m hm)]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]
  unfold wOf
  ring

end Assembly

theorem phiCov_eq (tab : Cov) (hok : tab.okB = true) (pt : List FE2) :
    phiCov tab pt = (tab.expand.map fun e => e.1 * eqAtF pt e.2).sum := by
  unfold phiCov
  split
  · rename_i hl
    obtain ⟨b0, bt, hb⟩ : ∃ b0 bt, pt.drop 22 = b0 :: bt := by
      cases h : pt.drop 22 with
      | nil => have := congrArg List.length h; simp [hl] at this
      | cons b0 bt => exact ⟨b0, bt, rfl⟩
    simp only [Cov.okB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    obtain ⟨hB, hS⟩ := hok
    have h0 : (pt.drop 22).headD 0 = b0 := by rw [hb]; rfl
    have ht : (pt.drop 22).tail = bt := by rw [hb]; rfl
    unfold covEval covSum
    simp only [grpSum, memT_eq, lk_eq, mkSEq_at, h0, ht, arr_foldl_sum, foldl_add_eq, zero_add]
    unfold Cov.expand
    rw [List.map_append, List.sum_append, sum_map_flatMap, List.map_map]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg List.sum (List.map_congr_left fun β hβ => ?_)
      have hβ8 : β < 8 := List.mem_range.mp hβ
      have ho : β / 2 < 4 := by omega
      obtain ⟨hr, hc⟩ := hB β hβ8
      simp only [Function.comp_apply, List.map_append, List.sum_append, sum_map_flatMap]
      rw [List.map_congr_left fun g hg => row_val pt hl b0 bt hb _ ho _ g (hr g hg),
        List.map_congr_left fun g hg => col_val pt hl b0 bt hb _ ho _ g (hc g hg)]
      rcases Bool.eq_false_or_eq_true (β % 2 == 1) with h | h <;>
        simp only [h, if_true, if_false, Bool.false_eq_true, List.sum_map_mul_left, wOf] <;> ring
    · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      obtain ⟨ho, hx⟩ := hS e he
      simp only [Function.comp_apply, eq3 pt hl _ _ _ ho hx]
  · rfl

/-! ## The start-up check -/

/-- An entry as `(c, idx)`. -/
def keyE (e : EntT) : FE2 × ℕ := (e.c, Lvm6.Ty.EntT.idxE e)

/-- A comparison of keys (any comparison makes the check sound; a total order makes it complete). -/
def keyLe (p q : FE2 × ℕ) : Bool :=
  p.2 < q.2 || (p.2 == q.2 && (p.1.re.val < q.1.re.val || (p.1.re.val == q.1.re.val && p.1.im.val ≤ q.1.im.val)))

/-- **The check**: the bounds, and the expansion sorted is the entries sorted. -/
def covCheck (tab : Cov) (es : List EntT) : Bool :=
  tab.okB && decide (tab.expand.mergeSort keyLe = (es.map keyE).mergeSort keyLe)

/-- **The cover-form `Φ_Q` is the entries' sum** once the check passed. -/
theorem phiCov_ents (tab : Cov) (es : List EntT) (h : covCheck tab es = true) (pt : List FE2) :
    phiCov tab pt = es.foldr (fun e acc => e.c * eqWT pt (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  simp only [covCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, heq⟩ := h
  have hp : tab.expand.Perm (es.map keyE) :=
    (List.mergeSort_perm tab.expand keyLe).symm.trans (heq ▸ List.mergeSort_perm (es.map keyE) keyLe)
  rw [phiCov_eq tab hok, (hp.map _).sum_eq, foldr_add_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp_apply, keyE, eqWT_eq]

/-! ## The cover (a hint) -/

/-- The index of a key in a growing table. -/
def idxIn (m : Std.HashMap ℕ ℕ) (keys : Array ℕ) (v : ℕ) : Std.HashMap ℕ ℕ × Array ℕ × ℕ :=
  match m.get? v with
  | some k => (m, keys, k)
  | none => (m.insert v keys.size, keys.push v, keys.size)

/-- **The cover of a list of entries**: pairs on the entries sorted by `(o, x, y)`; per bucket the smaller side as
the groups' keys. Not proved: `covCheck` decides whether it is right. -/
def mkCov (es : List EntT) : Cov := Id.run do
  let arr := (es.map fun e => (e.o, e.x, e.y, e.c)).toArray.qsort fun p q =>
    p.1 < q.1 || (p.1 == q.1 && (p.2.1 < q.2.1 || (p.2.1 == q.2.1 && p.2.2.1 < q.2.2.1)))
  let mut edges : Array (Array (ℕ × ℕ)) := Array.replicate 8 #[]
  let mut sgl : Array CSgl := #[]
  let mut skip := false
  for i in [0:arr.size] do
    if skip then
      skip := false
    else
      let (o, x, y, c) := arr[i]!
      let nxt := arr[i + 1]?
      if c = 1 ∧ o < 4 ∧ nxt = some (o, x, y + 1, xF) then
        let al := y % 2 == 0
        let β := 2 * o + (if al then 1 else 0)
        edges := edges.modify β (·.push (x, if al then y / 2 else (y - 1) / 2))
        skip := true
      else
        sgl := sgl.push ⟨o, x, c, y⟩
  let mut sm : Std.HashMap ℕ ℕ := {}
  let mut slots : Array ℕ := #[]
  let mut am : Std.HashMap ℕ ℕ := {}
  let mut als : Array ℕ := #[]
  let mut om : Std.HashMap ℕ ℕ := {}
  let mut ods : Array ℕ := #[]
  let mut rowsB : Array (Array CGrp) := #[]
  let mut colsB : Array (Array CGrp) := #[]
  for β in [0:8] do
    let ed := edges[β]!
    let al := β % 2 == 1
    let nr := (ed.foldl (fun (h : Std.HashSet ℕ) e => h.insert e.1) {}).size
    let nc := (ed.foldl (fun (h : Std.HashSet ℕ) e => h.insert e.2) {}).size
    let mut grp : Std.HashMap ℕ (Array CMem) := {}
    for (x, cl) in ed do
      let r := idxIn sm slots x
      sm := r.1; slots := r.2.1
      let ki ← if al then
          let r' := idxIn am als cl
          am := r'.1; als := r'.2.1
          pure r'.2.2
        else
          let r' := idxIn om ods cl
          om := r'.1; ods := r'.2.1
          pure r'.2.2
      if nr ≤ nc then grp := grp.insert x ((grp.getD x #[]).push ⟨ki, cl⟩)
      else grp := grp.insert cl ((grp.getD cl #[]).push ⟨r.2.2, x⟩)
    let gs : Array CGrp := grp.fold (fun acc key mem =>
      let k := if nr ≤ nc then (sm.getD key 0) else if al then am.getD key 0 else om.getD key 0
      acc.push ⟨k, key, mem⟩) #[]
    if nr ≤ nc then
      rowsB := rowsB.push gs; colsB := colsB.push #[]
    else
      rowsB := rowsB.push #[]; colsB := colsB.push gs
  return ⟨slots, als, ods, rowsB, colsB, sgl⟩

end Lvm6.V

end ScopeLvm6VTwTCov
end BroadPackedBundle0197

section BroadLvm6Q2Factor
-- New for H6 (shape B): the doubled typed circuit `Q2 = Q ⊕ Q` and its `Φ` factor lemma. Copy A keeps `Q`'s
-- entries, copy B's are `(o, x + 2^20, y + 2^21, c)`; on the 45-variable cube (matrix 2 bits, slot 21 bits, word
-- 22 bits) `Φ_Q2 (κ ++ r_x ++ [t_x] ++ r_y ++ [t_y]) = [(1 + t_x)(1 + t_y) + t_x t_y] · Φ_Q (κ ++ r_x ++ r_y)`
-- (characteristic 2: `1 − t = 1 + t`). So V evaluates `Φ_Q` once (H6-LOG Stage 0 G1).


/-!
# `Q2 = Q ⊕ Q` and `Φ_{Q2} = [(1+t_x)(1+t_y) + t_x t_y]·Φ_Q`

* `copyB e`: an entry moved to the second copy (`x + 2^xVars`, `y + 2^yVars`).
* `entsQ2 es = es ++ es.map copyB`; `idxQ2 e = o + 4·(x + 2^(xVars+1)·y)` (one more slot bit and one more word bit).
* `PhiQ2FE es pt`, `PhiQ2E Q lay pt`: `Φ` of the doubled entries (45 variables, the deployed order
  `κ ++ r_x ++ [t_x] ++ r_y ++ [t_y]`).
* **`phiQ2_factor`** (at `FE2`, any entry list in range), **`PhiQ2FE_factor`** (at `Q`'s entries),
  **`PhiQ2E_factor`** (over `E2`).
* `facQ2_char2`: the factor is `1 + t_x + t_y`.

The range hypothesis `EntsIn` (every entry has `x < 2^20`, `y < 2^21`; `o < 4` holds by `entsE`'s filter) is the
typed layout's own bound; it is an explicit premise here.
-/

set_option autoImplicit false

namespace Lvm6.Q2

open LeanVM.Parameters Lvm Lvm.Typed Lvm.E2V Lvm.Loop
open Lvm6.Ty (entsE PhiQFE PhiQE)

/-- An entry of copy B: slot `x + 2^20`, word `y + 2^21`. -/
def copyB (e : EntT) : EntT := ⟨e.o, e.x + 2 ^ xVars, e.y + 2 ^ yVars, e.c⟩

/-- **Two-circuit combined entries**: copy 0 (`es0`) then copy 1 (`es1` shifted by `copyB`). -/
def entsTwo (es0 es1 : List EntT) : List EntT := es0 ++ es1.map copyB

/-- **The doubled entries**: copy A then copy B. -/
def entsQ2 (es : List EntT) : List EntT := entsTwo es es

/-- An entry's index on `Φ_{Q2}`'s 45-variable cube: matrix (2 bits), slot (21 bits), word (22 bits). -/
def idxQ2 (e : EntT) : ℕ := e.o + 4 * (e.x + 2 ^ (xVars + 1) * e.y)

/-- `Φ` of two combined circuits' entries, at a point of 45 coordinates. -/
def PhiTwoFE (es0 es1 : List EntT) (pt : List FE2) : FE2 :=
  (entsTwo es0 es1).foldr (fun e acc ↦ e.c * eqWT pt (idxQ2 e) + acc) 0

/-- **`Φ_{two}` over `E2`** (45 variables). -/
def PhiTwoE (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (pt : List E2) : E2 :=
  FE2.toE2 (PhiTwoFE (entsE Q0 lay0) (entsE Q1 lay1) (pt.map ofE2))

/-- `Φ` of the doubled entries, at a point of 45 coordinates. -/
def PhiQ2FE (es : List EntT) (pt : List FE2) : FE2 := PhiTwoFE es es pt

/-- **`Φ_{Q2}` over `E2`** (45 variables). -/
def PhiQ2E (Q : Program) (lay : Lay) (pt : List E2) : E2 := PhiTwoE Q lay Q lay pt

/-- Copy-0 selector factor `(1 + t_x)(1 + t_y) = eq([t_x], 0) · eq([t_y], 0)`. -/
def fac0 {F : Type} [Field F] (tx ty : F) : F := (1 + tx) * (1 + ty)

/-- Copy-1 selector factor `t_x · t_y = eq([t_x], 1) · eq([t_y], 1)`. -/
def fac1 {F : Type} [Field F] (tx ty : F) : F := tx * ty

/-- The copy factor `(1 + t_x)(1 + t_y) + t_x t_y` (`eq((t_x, t_y), (0,0)) + eq((t_x, t_y), (1,1))`). -/
def facQ2 {F : Type} [Field F] (tx ty : F) : F := fac0 tx ty + fac1 tx ty

/-- The entries lie in `Q`'s cube: matrix `< 4`, slot `< 2^20`, word `< 2^21`. -/
def EntsIn (es : List EntT) : Prop := ∀ e ∈ es, e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars

/-! ## The algebra -/

section Alg

variable {F : Type} [Field F]

/-- A point split in two at an index split in two. -/
theorem eqAtF_split2 (a b : List F) {u : ℕ} (hu : u < 2 ^ a.length) (v : ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v) = eqAtF a u * eqAtF b v := by
  rw [eqAtF_append, eqAtF_mod a (u + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, zero_add]

theorem eqAtF_single (t : F) (b : ℕ) (hb : b < 2) : eqAtF [t] b = if b = 1 then t else 1 + t := by
  interval_cases b <;> simp [eqAtF_succ]

/-- **One entry's weight**: copy `b ∈ {0, 1}` of an entry in range, at the 45-variable point. -/
theorem eqAtF_copy (κx ry : List F) (tx ty : F) (hκx : κx.length = 22) (hry : ry.length = 21)
    {o x y : ℕ} (ho : o < 4) (hx : x < 2 ^ 20) (hy : y < 2 ^ 21) (b : ℕ) (hb : b < 2) :
    eqAtF (κx ++ [tx] ++ ry ++ [ty]) (o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b))) =
      eqAtF (κx ++ ry) (o + 4 * (x + 2 ^ 20 * y)) * (eqAtF [tx] b * eqAtF [ty] b) := by
  have hu : o + 4 * x < 2 ^ κx.length := by rw [hκx]; omega
  have e1 : o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b)) =
      (o + 4 * x) + 2 ^ κx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)) := by
    rw [hκx, hry]; simp only [List.length_singleton]; ring
  have e2 : o + 4 * (x + 2 ^ 20 * y) = (o + 4 * x) + 2 ^ κx.length * y := by rw [hκx]; ring
  rw [e1, e2, List.append_assoc, List.append_assoc, eqAtF_split2 _ _ hu, eqAtF_split2 _ _ hu,
    eqAtF_split2 [tx] _ (by simpa using hb), eqAtF_split2 ry _ (by rw [hry]; exact hy)]
  ring

/-- Copy-0 and copy-1 `eq` factors. -/
theorem eq_fac0 (tx ty : F) : eqAtF [tx] 0 * eqAtF [ty] 0 = fac0 tx ty := by
  simp [eqAtF_succ, fac0]

theorem eq_fac1 (tx ty : F) : eqAtF [tx] 1 * eqAtF [ty] 1 = fac1 tx ty := by
  simp [eqAtF_succ, fac1]

/-- Two copies' weights add to the factor. -/
theorem copies_sum (tx ty : F) : eqAtF [tx] 0 * eqAtF [ty] 0 + eqAtF [tx] 1 * eqAtF [ty] 1 = facQ2 tx ty := by
  simp [eqAtF_succ, facQ2, fac0, fac1]

/-- In characteristic 2 the factor is `1 + t_x + t_y`. -/
theorem facQ2_char2 [CharP F 2] (tx ty : F) : facQ2 tx ty = 1 + tx + ty := by
  unfold facQ2 fac0 fac1
  linear_combination (tx * ty) * CharTwo.two_eq_zero (R := F)

end Alg

/-! ## The factor lemma -/

theorem eqWT_copyA (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) (e : EntT)
    (he : e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 0 * eqAtF [ty] 0) := by
  have e1 : idxQ2 e = e.o + 4 * (e.x + 2 ^ 20 * 0 + 2 ^ 21 * (e.y + 2 ^ 21 * 0)) := by
    unfold idxQ2; simp only [xVars]; ring
  have e2 : Lvm6.Ty.EntT.idxE e = e.o + 4 * (e.x + 2 ^ 20 * e.y) := by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq, Lvm6.V.eqWT_eq, e1, e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 0 (by norm_num)]

theorem eqWT_copyB (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) (e : EntT)
    (he : e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 (copyB e)) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 1 * eqAtF [ty] 1) := by
  have e1 : idxQ2 (copyB e) = e.o + 4 * (e.x + 2 ^ 20 * 1 + 2 ^ 21 * (e.y + 2 ^ 21 * 1)) := by
    unfold idxQ2 copyB; simp only [xVars, yVars]; ring
  have e2 : Lvm6.Ty.EntT.idxE e = e.o + 4 * (e.x + 2 ^ 20 * e.y) := by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq, Lvm6.V.eqWT_eq, e1, e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 1 (by norm_num)]

private theorem foldr_eq_sum {α : Type} (g : α → FE2) (l : List α) :
    l.foldr (fun e acc ↦ g e + acc) 0 = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **Two-circuit factor lemma**: `Φ_{two}(es0, es1)` at `κx ++ [tx] ++ ry ++ [ty]` splits into
`fac0 tx ty · Φ(es0) + fac1 tx ty · Φ(es1)`. -/
theorem phiTwo_factor (es0 es1 : List EntT) (h0 : EntsIn es0) (h1 : EntsIn es1)
    (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoFE es0 es1 (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * es0.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 +
      fac1 tx ty * es1.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  unfold PhiTwoFE entsTwo
  rw [foldr_eq_sum, foldr_eq_sum, foldr_eq_sum, List.map_append, List.sum_append, List.map_map]
  have hA : (es0.map fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)).sum =
      fac0 tx ty * (es0.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum := by
    rw [mul_comm, ← List.sum_map_mul_right, ← eq_fac0]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [eqWT_copyA κx ry tx ty hκx hry e (h0 e he), mul_assoc]
  have hB : (es1.map ((fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)) ∘ copyB)).sum =
      fac1 tx ty * (es1.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum := by
    rw [mul_comm, ← List.sum_map_mul_right, ← eq_fac1]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    simp only [Function.comp_apply]
    rw [show (copyB e).c = e.c from rfl, eqWT_copyB κx ry tx ty hκx hry e (h1 e he), mul_assoc]
  rw [hA, hB]

theorem PhiTwoFE_factor (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : EntsIn (entsE Q0 lay0)) (h1 : EntsIn (entsE Q1 lay1))
    (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoFE (entsE Q0 lay0) (entsE Q1 lay1) (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * PhiQFE Q0 lay0 (κx ++ ry) + fac1 tx ty * PhiQFE Q1 lay1 (κx ++ ry) :=
  phiTwo_factor _ _ h0 h1 κx ry tx ty hκx hry

theorem PhiTwoE_factor (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : EntsIn (entsE Q0 lay0)) (h1 : EntsIn (entsE Q1 lay1))
    (κx ry : List E2) (tx ty : E2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoE Q0 lay0 Q1 lay1 (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * PhiQE Q0 lay0 (κx ++ ry) + fac1 tx ty * PhiQE Q1 lay1 (κx ++ ry) := by
  unfold PhiTwoE PhiQE
  have hm : (κx ++ [tx] ++ ry ++ [ty]).map ofE2 = κx.map ofE2 ++ [ofE2 tx] ++ ry.map ofE2 ++ [ofE2 ty] := by
    simp
  have h := PhiTwoFE_factor Q0 lay0 Q1 lay1 h0 h1 (κx.map ofE2) (ry.map ofE2) (ofE2 tx) (ofE2 ty)
    (by simp [hκx]) (by simp [hry])
  have hr : ∀ y : E2, Lvm.FE2.toE2 (ofE2 y) = y := fun y ↦ Lvm.FE2.toE2_ofE2 y
  have hf0 : Lvm.FE2.toE2 (fac0 (ofE2 tx) (ofE2 ty)) = fac0 tx ty := by
    unfold fac0
    rw [← Lvm.FE2.ringEquivE2_apply, map_mul, map_add, map_add, map_one,
      Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, hr, hr]
  have hf1 : Lvm.FE2.toE2 (fac1 (ofE2 tx) (ofE2 ty)) = fac1 tx ty := by
    unfold fac1
    rw [← Lvm.FE2.ringEquivE2_apply, map_mul, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, hr, hr]
  rw [hm, h, List.map_append, ← Lvm.FE2.ringEquivE2_apply, map_add, map_mul, map_mul,
    Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply,
    hf0, hf1]

/-- **The factor lemma** (any entries in range): `Φ` of the doubled entries at `κx ++ [t_x] ++ r_y ++ [t_y]` is
the factor times `Φ` of the entries at `κx ++ r_y` (`κx = κ ++ r_x`, 22 coordinates; `r_y`, 21). -/
theorem phiQ2_factor (es : List EntT) (hes : EntsIn es) (κx ry : List FE2) (tx ty : FE2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2FE es (κx ++ [tx] ++ ry ++ [ty]) =
      facQ2 tx ty * es.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  rw [PhiQ2FE, phiTwo_factor es es hes hes κx ry tx ty hκx hry, ← add_mul, facQ2]

/-- **At `Q`'s entries** (`Lvm6.Ty.PhiQFE`, the 43-variable `Φ_Q`). -/
theorem PhiQ2FE_factor (Q : Program) (lay : Lay) (hin : EntsIn (entsE Q lay)) (κx ry : List FE2) (tx ty : FE2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2FE (entsE Q lay) (κx ++ [tx] ++ ry ++ [ty]) = facQ2 tx ty * PhiQFE Q lay (κx ++ ry) :=
  phiQ2_factor _ hin κx ry tx ty hκx hry

/-- **Over `E2`**: `Φ_{Q2}(κx ++ [t_x] ++ r_y ++ [t_y]) = facQ2 t_x t_y · Φ_Q(κx ++ r_y)`. -/
theorem PhiQ2E_factor (Q : Program) (lay : Lay) (hin : EntsIn (entsE Q lay)) (κx ry : List E2) (tx ty : E2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2E Q lay (κx ++ [tx] ++ ry ++ [ty]) = facQ2 tx ty * PhiQE Q lay (κx ++ ry) := by
  rw [PhiQ2E, PhiTwoE_factor Q lay Q lay hin hin κx ry tx ty hκx hry, ← add_mul, facQ2]

/-- Entries of copy B are past copy A's cube in both slot and word (the two copies' cells do not meet). -/
theorem copyB_apart (e : EntT) (he : e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    2 ^ xVars ≤ (copyB e).x ∧ (copyB e).x < 2 ^ (xVars + 1) ∧
      2 ^ yVars ≤ (copyB e).y ∧ (copyB e).y < 2 ^ (yVars + 1) := by
  simp only [copyB, xVars, yVars] at he ⊢; omega

end Lvm6.Q2
end BroadLvm6Q2Factor
