-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirIface, its leanVM and recursion.fast predecessors.
import R15Open
import Lvm6WhirIface
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Finset

theorem ballD_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballD (h ++ l) = ballD h := by
  have hw : wordE true 0 (0 + 7) 18 (commits (h ++ l)) = wordE true 0 (0 + 7) 18 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ball ladD decD _ (h ++ l) = ball ladD decD _ h
  unfold ball
  simp only [ladD_word, hw]

def candsD (h : List Ev) : Set Stack := {q | q ∈ ballD h ∧ (claim0 h).Holds 24 q}

def pinnedD (h : List Ev) : Prop := HasOod h ∧ (candsD h).Subsingleton

theorem candsD_append {h : List Ev} (hp : HasOod h) (l : List Ev) : candsD (h ++ l) = candsD h := by
  unfold candsD
  rw [ballD_append hp.1, claim0_append hp]

theorem ballD_eq (h : List Ev) : ballD h = decD '' ↑(tupleList (domE 18 (by norm_num))
    (wordE true 0 (0 + 7) 18 (commits h)) (186153 - 7) (2 ^ 17 - 1 + 7)) := by
  show ball ladD decD _ h = _
  unfold ball
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]
  rfl

theorem ballD_card (h : List Ev) : (ballD h).Finite ∧ (ballD h).ncard ≤ 49 := by
  rw [ballD_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

noncomputable def ID : OpeningIface where
  cands := candsD
  pinned := pinnedD
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsD_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballD
  L₀ := 49
  ball_card h _ := ballD_card h
  ball_append h l hp := ballD_append hp.1.1 l
  cands_append h l hp := candsD_append hp.1 l
  cands_sub _ _ hq := hq.1

theorem eqPt_rot (b p : List E2) (hb : b.length = 24) (hp : p.length = 24) :
    eqPt b (p.drop 7 ++ p.take 7) = eqPt (b.drop 17 ++ b.take 17) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 17 b]
  conv_rhs => rw [← List.take_append_drop 7 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem padD_eq_padN (y : List E2) : padD y = padN 24 y := rfl

theorem MA_w₀ (cl : StackClaim6) (hcl : cl.Multiaffine 24) : MA 24 (w₀ cl).2 := by
  have hfun : (w₀ cl).2 = fun y ↦ ∑ x : Fin (2 ^ 24), cl.1 (boolPt 24 x) *
      eqPt ((boolPt 24 x).drop 17 ++ (boolPt 24 x).take 17) (padN 24 y) := by
    funext y
    show cl.1 ((padD y).drop 7 ++ (padD y).take 7) = _
    have hl : ((padD y).drop 7 ++ (padD y).take 7).length = 24 := by simp [padD]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rot _ _ (by simp [boolPt]) (by simp [padD]), padD_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 24 x).drop 17 ++ (boolPt 24 x).take 17).length = 24 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 24 x).drop 17 ++ (boolPt 24 x).take 17)
  rwa [hlen] at this

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.ballD_card
#print axioms Lvm6.Whir.H19.ID
#print axioms Lvm6.Whir.H19.MA_w₀
