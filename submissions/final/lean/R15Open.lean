-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirOpen, its leanVM and recursion.fast predecessors.
import R15Ladder
import Lvm6WhirOpen
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal
noncomputable def decD (U : Tup E2 (0 + 7)) : Stack := fun x ↦
  (lowMsgF 17 (U fun i ↦ x.testBit (17 + i)) fun i ↦ x.testBit i).re

def ballD (h : List Ev) : Set Stack :=
  {q | q ∈ ball ladD decD (264845 - 7) h}

theorem wordE_im (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 7) → Bool) (p : Fin (2 ^ 19)) :
    (wordE true 0 (0 + 7) 19 cs u p).im = 0 := by
  unfold wordE
  split
  · simp [laneRow, QuadraticAlgebra.algebraMap_im]
  · rfl

theorem lane_lifts (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 17 - 1 + 7) U)
    (hag : 264845 - 7 ≤ (agree (domE 19 (by norm_num)) U (wordE true 0 (0 + 7) 19 cs)).card)
    (u : Fin (0 + 7) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 19) ↦ K.ofBits p) (fun p q hpq ↦ ?_)
    (agree (domE 19 (by norm_num)) U (wordE true 0 (0 + 7) 19 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 19 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at this
    rw [this, wordE_im]

theorem algebraMap_re_lowMsgF (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 17 - 1 + 7) U)
    (hag : 264845 - 7 ≤ (agree (domE 19 (by norm_num)) U (wordE true 0 (0 + 7) 19 cs)).card)
    (u : Fin (0 + 7) → Bool) (c : Fin 17 → Bool) :
    algebraMap K E2 (lowMsgF 17 (U u) c).re = lowMsgF 17 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

noncomputable def idxD : (Fin (0 + 7) → Bool) × (Fin 17 → Bool) ≃ Fin (2 ^ 24) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 24)

theorem testBit_idxD (p : (Fin (0 + 7) → Bool) × (Fin 17 → Bool)) (i : Fin 24) :
    (idxD p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxD, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 17) (n := 7) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_eq (μ x : ℕ) :
    boolPt μ x = List.ofFn fun i : Fin μ ↦ (if x.testBit i then (1 : E2) else 0) :=
  List.ext_getElem (by simp [boolPt]) fun i h1 h2 ↦ by simp [boolPt]

theorem boolPt_idxD (p : (Fin (0 + 7) → Bool) × (Fin 17 → Bool)) :
    boolPt 24 (idxD p) = bl p.2 ++ bl p.1 := by
  rw [boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxD]
  refine Fin.addCases (m := 17) (n := 7) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem decD_idxD (U : Tup E2 (0 + 7)) (p : (Fin (0 + 7) → Bool) × (Fin 17 → Bool)) :
    decD U (idxD p) = (lowMsgF 17 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 7) ↦ (idxD p : ℕ).testBit (17 + i)) = p.1 := by
    funext i
    have := testBit_idxD p (Fin.natAdd 17 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 17 ↦ (idxD p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxD p (Fin.castAdd 7 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 17 (U fun i ↦ (idxD p : ℕ).testBit (17 + i)) fun i ↦ (idxD p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_w₀ (cl : StackClaim6) (U : Tup E2 (0 + 7)) :
    WtE.den (w₀ cl) U = ∑ u : Fin (0 + 7) → Bool, ∑ c : Fin 17 → Bool,
      cl.1 ((bl u ++ bl c).drop 7 ++ (bl u ++ bl c).take 7) * lowMsgF 17 (U u) c := by
  show denE (m := 0 + 7) 17 (w₀ cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padD (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padD, bl]) fun i h1 h2 ↦ by
      simp only [padD, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [w₀, hp]

theorem hholdD (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 17 - 1 + 7) U)
    (hag : 264845 - 7 ≤ (agree (domE 19 (by norm_num)) U (wordE true 0 (0 + 7) 19 cs)).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : cl.Holds 24 (decD U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀, ← idxD.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 7 := by simp [bl]
  rw [boolPt_idxD, decD_idxD, algebraMap_re_lowMsgF cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

theorem openSpecD (cl : StackClaim6) (hma : MA 24 (w₀ cl).2) :
    Nonempty (Spec (whirP cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballD (fun q ↦ cl.Holds 24 q) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0) :=
  openSpecL ladD (264845 - 7) ladD_ok decD (fun q ↦ cl.Holds 24 q) (w₀ cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdD cl cs U hU hag hW

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.decD_idxD
#print axioms Lvm6.Whir.H19.hholdD
#print axioms Lvm6.Whir.H19.openSpecD
