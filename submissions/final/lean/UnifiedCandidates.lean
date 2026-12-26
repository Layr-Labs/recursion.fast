import UnifiedLadder
import Lvm6Inner4Whir4Ext

set_option autoImplicit false
namespace Packed674.Unified
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

theorem lane_im (row : List K) (s : ℕ) : (lane row s).im = 0 := by
  unfold lane
  split_ifs
  · unfold lane4KContig
    split_ifs
    · exact QuadraticAlgebra.algebraMap_im _
    · rfl
  · unfold lane4KTree96
    cases leaf4LaneIdx (s - 128) with
    | none => rfl
    | some k => exact QuadraticAlgebra.algebraMap_im _

theorem lane_real (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (u : Fin 8 → Bool) (p : Fin (2 ^ 22)) :
    (word4K lane 0 8 22 cs u p).im = 0 := by
  unfold word4K
  cases cs[0]? with
  | none => rfl
  | some c => exact lane_im _ _

/-- Both projections share the same tuple of polynomials. -/
noncomputable def dec4 (U : Tup E2 (0 + 8)) : Stack := fun x =>
  (lowMsgF 14 (U fun i => x.testBit (14 + i)) fun i => x.testBit i).re

/-- Level-0 decoded ball for a commitment list `cs` and full 64-bit `K` lane reader `lane`. -/
noncomputable def ballC4 (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Set Stack :=
  dec4 '' ↑(tupleList (domE 22 (by norm_num))
    (word4K lane 0 8 22 cs) (265000 - 8) (2 ^ 14 - 1 + 8))

/-- Level-0 decoded ball of a history `h`. -/
noncomputable def ball4 (h : List Ev) : Set Stack :=
  ballC4 (commits h)

theorem ballC4_finite (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4 cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballC4_card (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4_finite cs).toFinset.card ≤ 708 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballC4_finite cs)]
  unfold ballC4
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_tupleList_le_jl _ _ _ _ (by decide)

theorem ball4_card (h : List Ev) :
    (ball4 h).Finite ∧ (ball4 h).ncard ≤ 708 := by
  refine ⟨ballC4_finite (commits h), ?_⟩
  rw [ball4, Set.ncard_eq_toFinset_card _ (ballC4_finite (commits h))]
  exact ballC4_card (commits h)

theorem ball4_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ball4 (h ++ l) = ball4 h := by
  have hw : word4K lane 0 8 22 (commits (h ++ l)) = word4K lane 0 8 22 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [word4K]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  unfold ball4 ballC4
  rw [hw]

theorem lane_lifts4
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 8))
    (hU : DegLE (2 ^ 14 - 1 + 8) U)
    (hag : 265000 - 8 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 8 22 cs)).card)
    (u : Fin (0 + 8) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 22) => K.ofBits p) (fun p q hpq => ?_)
    (agree (domE 22 (by norm_num)) U (word4K lane 0 8 22 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx => ?_) j
  · exact (domE 22 (by norm_num)).injective (congrArg (algebraMap K E2) hpq)
  · rw [mem_agree] at hx
    have hux := hx u
    rw [show domE 22 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at hux
    rw [hux, lane_real]

theorem algebraMap_re_lowMsgF4
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 8))
    (hU : DegLE (2 ^ 14 - 1 + 8) U)
    (hag : 265000 - 8 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 8 22 cs)).card)
    (u : Fin (0 + 8) → Bool) (c : Fin 14 → Bool) :
    algebraMap K E2 (lowMsgF 14 (U u) c).re = lowMsgF 14 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts4 cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- Stack index equivalence for `M = 22 = 14 + 8`. -/
noncomputable def idx4 : (Fin (0 + 8) → Bool) × (Fin 14 → Bool) ≃ Fin (2 ^ 22) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 22)

theorem testBit_idx4 (p : (Fin (0 + 8) → Bool) × (Fin 14 → Bool)) (i : Fin 22) :
    (idx4 p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idx4, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 14) (n := 8) (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idx4 (p : (Fin (0 + 8) → Bool) × (Fin 14 → Bool)) :
    boolPt 22 (idx4 p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1; funext i
  rw [testBit_idx4]
  refine Fin.addCases (m := 14) (n := 8) (fun a => ?_) (fun b => ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem dec4_idx4 (U : Tup E2 (0 + 8)) (p : (Fin (0 + 8) → Bool) × (Fin 14 → Bool)) :
    dec4 U (idx4 p) = (lowMsgF 14 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 8) => (idx4 p : ℕ).testBit (14 + i)) = p.1 := by
    funext i
    have := testBit_idx4 p (Fin.natAdd 14 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 14 => (idx4 p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idx4 p (Fin.castAdd 8 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 14 (U fun i => (idx4 p : ℕ).testBit (14 + i)) fun i => (idx4 p : ℕ).testBit i).re = _
  rw [e1, e2]

/-- Level-0 WHIR weight for a `M = 22` `StackClaim6` (first `8` vars = L0 fold lanes, next `14` = message). -/
def w₀4 (cl : StackClaim6) : WtE.Wt (0 + 8) :=
  ⟨14, fun y => cl.1 ((padN 22 y).drop 8 ++ (padN 22 y).take 8)⟩

theorem eqPt_rot22 (b p : List E2) (hb : b.length = 22) (hp : p.length = 22) :
    eqPt b (p.drop 8 ++ p.take 8) = eqPt (b.drop 14 ++ b.take 14) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 14 b]
  conv_rhs => rw [← List.take_append_drop 8 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem MA_w₀4 (cl : StackClaim6) (hcl : cl.Multiaffine 22) : MA 22 (w₀4 cl).2 := by
  have hfun : (w₀4 cl).2 = fun y => ∑ x : Fin (2 ^ 22), cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 14 ++ (boolPt 22 x).take 14) (padN 22 y) := by
    funext y
    show cl.1 ((padN 22 y).drop 8 ++ (padN 22 y).take 8) = _
    have hl : ((padN 22 y).drop 8 ++ (padN 22 y).take 8).length = 22 := by simp [padN]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eqPt_rot22 _ _ (by simp [boolPt]) (by simp [padN])]
  rw [hfun]
  refine MA_sum _ _ fun x _ => MA_mul_const _ ?_
  have hlen : ((boolPt 22 x).drop 14 ++ (boolPt 22 x).take 14).length = 22 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 22 x).drop 14 ++ (boolPt 22 x).take 14)
  rwa [hlen] at this

theorem den_w₀4 (cl : StackClaim6) (U : Tup E2 (0 + 8)) :
    WtE.den (w₀4 cl) U = ∑ u : Fin (0 + 8) → Bool, ∑ c : Fin 14 → Bool,
      cl.1 ((bl u ++ bl c).drop 8 ++ (bl u ++ bl c).take 8) * lowMsgF 14 (U u) c := by
  show denE (m := 0 + 8) 14 (w₀4 cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hp : padN 22 (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padN, bl]) fun i h1 h2 => by
      simp only [padN, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [w₀4, hp]

theorem hhold4
    (cl : StackClaim6) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 8))
    (hU : DegLE (2 ^ 14 - 1 + 8) U)
    (hag : 265000 - 8 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 8 22 cs)).card)
    (hW : WtE.den (w₀4 cl) U = cl.2) : cl.Holds 22 (dec4 U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀4, ← idx4.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hlen : (bl u).length = 8 := by simp [bl]
  rw [boolPt_idx4, dec4_idx4, algebraMap_re_lowMsgF4 cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]


end Packed674.Unified
