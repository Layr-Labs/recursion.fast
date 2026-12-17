-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`, zero SpongeTranspose): the WHIR opening seam over the slack ladder
-- `ladB` (`Subfield32Ladder`; level 0 folds 6 lane bits at height 26, `κ = 16`): decoding a level-0 tuple
-- to a stack of `2^22` words (`decDB = plainDecDB`), batched claim weight (`w₀B = plainW₀B`), opening program
-- `whirPB`, `openSpecDB`, level-0 ball `ballDB` (degree `≤ 2^16 + 5`, agreement `≥ 2,111,251`, `L₀ = 2326`),
-- and candidate seam **`IDB : OpeningIface`**.
import Subfield32Ladder
import Lvm6WhirOpen
import Lvm6VBOod
import Lvm6TowerBridge

/-!
# The opening seam at shape B (`M = 22`, zero transpose)

* `padDB`, **`w₀B`** (`(16, fun y ↦ cl(y[6..22) ++ y[..6)))`), `MA_w₀B`, **`whirPB cl = ladPS chalE2T ladB (w₀B cl) cl.2`**.
* `decDB` (`= plainDecDB`: word `x = r + 2^16·lane`, `lane < 64`), `idxDB`, `plainDecDB_idxDB`, `den_plainW₀B`,
  `hholdDB`, **`openSpecDB`**.
* `ballDB`, `ballDB_append`, `candsDB`, `pinnedDB`, `ballDB_card` (`≤ 995`), **`IDB`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-- The level-0 point padded to the 21 stack variables. -/
def padDB (y : List E2) : List E2 := List.ofFn fun i : Fin 21 ↦ y.getD i 0

/-- **The batched claim's weight at shape B's level 0**: `Φ(y) = cl(y[6..21) ++ y[..6))` (the lane bits are the stack
index's top six bits). -/
noncomputable def plainW₀B (cl : (List E2 → E2) × E2) : WtE.Wt (0 + 6) :=
  (15, fun y ↦ cl.1 ((padDB y).drop 6 ++ (padDB y).take 6))

noncomputable def w₀B (cl : StackClaim6) : WtE.Wt (0 + 6) :=
  plainW₀B cl

/-- **The shape-B opening program** of a batched claim: the slack ladder (threshold groups, two OOD points per
level, final-level bind `.B` after `readFs`). -/
noncomputable def whirPB (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladPS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2

theorem ladB_word : Lvm6.Subfield32.Deployed.ladB.word = wordE true 0 (0 + 6) 25 := rfl

theorem ladB_ok' : LadOKS Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB (1055113 - 6) := Lvm6.Subfield32.Deployed.ladB_ok

theorem ladB_ok_mchg' : LadOKSMchg Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB 25 (1055113 - 6) :=
  Lvm6.Subfield32.Deployed.ladB_ok_mchg

/-- **The stack a shape-B level-0 tuple decodes to**: word `x = r + 2^15·lane` is the `K` part of
`lowMsg_15(U_lane)(r)` (bits `0..14` of `x` are `r`, bits `15..20` the lane). -/
noncomputable def plainDecDB (U : Tup E2 (0 + 6)) : Stack := fun x ↦
  (lowMsgF 15 (U fun i ↦ x.testBit (15 + i)) fun i ↦ x.testBit i).re

noncomputable def decDB (U : Tup E2 (0 + 6)) : Stack :=
  plainDecDB U

/-- **The level-0 ball at shape B** of a history. -/
def ballDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballS Lvm6.Subfield32.Deployed.ladB decDB (1055113 - 6) h}

theorem eqPt_rotB (b p : List E2) (hb : b.length = 21) (hp : p.length = 21) :
    eqPt b (p.drop 6 ++ p.take 6) = eqPt (b.drop 15 ++ b.take 15) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 15 b]
  conv_rhs => rw [← List.take_append_drop 6 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem padDB_eq_padN (y : List E2) : padDB y = padN 21 y := rfl

/-- **A multiaffine claim on 21 variables gives a multiaffine level-0 table** (`wokE 15 6`'s `MA`). -/
theorem MA_plainW₀B (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (plainW₀B cl).2 := by
  have hfun : (plainW₀B cl).2 = fun y ↦ ∑ x : Fin (2 ^ 21), cl.1 (boolPt 21 x) *
      eqPt ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15) (padN 21 y) := by
    funext y
    show cl.1 ((padDB y).drop 6 ++ (padDB y).take 6) = _
    have hl : ((padDB y).drop 6 ++ (padDB y).take 6).length = 21 := by simp [padDB]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rotB _ _ (by simp [boolPt]) (by simp [padDB]), padDB_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15).length = 21 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15)
  rwa [hlen] at this

theorem MA_w₀B (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (w₀B cl).2 :=
  MA_plainW₀B cl hcl

noncomputable def idxDB : (Fin (0 + 6) → Bool) × (Fin 15 → Bool) ≃ Fin (2 ^ 21) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 21)

theorem testBit_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) (i : Fin 21) :
    (idxDB p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxDB, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    boolPt 21 (idxDB p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxDB]
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem plainDecDB_idxDB (U : Tup E2 (0 + 6)) (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    plainDecDB U (idxDB p) = (lowMsgF 15 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 6) ↦ (idxDB p : ℕ).testBit (15 + i)) = p.1 := by
    funext i
    have := testBit_idxDB p (Fin.natAdd 15 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 15 ↦ (idxDB p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxDB p (Fin.castAdd 6 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 15 (U fun i ↦ (idxDB p : ℕ).testBit (15 + i)) fun i ↦ (idxDB p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_plainW₀B (cl : StackClaim6) (U : Tup E2 (0 + 6)) :
    WtE.den (plainW₀B cl) U = ∑ u : Fin (0 + 6) → Bool, ∑ c : Fin 15 → Bool,
      cl.1 ((bl u ++ bl c).drop 6 ++ (bl u ++ bl c).take 6) * lowMsgF 15 (U u) c := by
  show denE (m := 0 + 6) 15 (plainW₀B cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padDB (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padDB, bl]) fun i h1 h2 ↦ by
      simp only [padDB, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [plainW₀B, hp]

/-- The word of commitment `0` at height 25 reads `K` values. -/
theorem wordE_im22B (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 6) → Bool) (p : Fin (2 ^ 25)) :
    (wordE true 0 (0 + 6) 25 cs u p).im = 0 := by
  unfold wordE
  split
  · simp [laneVal, QuadraticAlgebra.algebraMap_im]
  · rfl

/-- A shape B ball tuple's lanes have `K` coefficients. -/
theorem lane_lifts22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (u : Fin (0 + 6) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 25) ↦ Lvm6.Subfield32.point p) (fun p q hpq ↦ ?_)
    (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 25 (by norm_num) x = algebraMap K E2 (Lvm6.Subfield32.point x) from rfl] at this
    rw [this, wordE_im22B]

/-- On the shape B ball, the decoding is exact. -/
theorem algebraMap_re_lowMsgF22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (u : Fin (0 + 6) → Bool) (c : Fin 15 → Bool) :
    algebraMap K E2 (lowMsgF 15 (U u) c).re = lowMsgF 15 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts22B cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- **On the shape B ball the weight `plainW₀B cl` is the claim.** -/
theorem plainHoldDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (hW : WtE.den (plainW₀B cl) U = cl.2) : cl.Holds 21 (plainDecDB U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_plainW₀B, ← idxDB.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 6 := by simp [bl]
  rw [boolPt_idxDB, plainDecDB_idxDB, algebraMap_re_lowMsgF22B cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

theorem hholdDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (hW : WtE.den (w₀B cl) U = cl.2) : cl.Holds 21 (decDB U) :=
  plainHoldDB cl cs U hU hag hW

/-- **The final shape's opening in S's `stackedSpec` form** (`I.ball := ballDB`, `εIB = epsIBNum·2^-139`). -/
theorem openSpecDB (cl : StackClaim6) (hma : MA 21 (w₀B cl).2) :
    Nonempty (Spec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballDB (fun q ↦ cl.Holds 21 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn 0 0) :=
  openSpecLS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (1055113 - 6) ladB_ok' decDB (fun q ↦ cl.Holds 21 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-- **Adaptive MCHG-Merkle opening spec** for `whirPB cl` (`εIB = epsIBNum·2^-139`, `A_eff = A_end + ΔA`). -/
theorem openASpecDB (cl : StackClaim6) (hma : MA 21 (w₀B cl).2) :
    Nonempty (ASpec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ (∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)) ∧
        Doomed ballDB (fun q ↦ cl.Holds 21 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn) :=
  openASpecLS Lvm6.Subfield32.Deployed.ladB 25 (1055113 - 6) ladB_ok_mchg decDB (fun q ↦ cl.Holds 21 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-! ## The seam -/

/-- The shape B ball depends only on the first commitment. -/
theorem ballDB_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballDB (h ++ l) = ballDB h := by
  have hw : wordE true 0 (0 + 6) 25 (commits (h ++ l)) = wordE true 0 (0 + 6) 25 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ballS Lvm6.Subfield32.Deployed.ladB decDB _ (h ++ l) = ballS Lvm6.Subfield32.Deployed.ladB decDB _ h
  unfold ballS
  simp only [ladB_word, hw]

/-- **The candidates at shape B**: ball members satisfying both OOD claims of the history (two points, `M = 21`). -/
def candsDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballDB h ∧ (claim0B h).Holds 21 q ∧ (claim1B h).Holds 21 q}

/-- **The pin at shape B**: the OOD answer is in the history and at most one candidate. -/
def pinnedDB (h : List Ev) : Prop := HasOodB h ∧ (candsDB h).Subsingleton

/-- The shape B candidates are fixed once the OOD answer is in. -/
theorem candsDB_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : candsDB (h ++ l) = candsDB h := by
  unfold candsDB
  rw [ballDB_append hp.1, claim0B_append hp, claim1B_append hp]

/-- The shape B ball as the decoded Johnson list. -/
theorem ballDB_eq (h : List Ev) : ballDB h = decDB '' ↑(tupleList (domE 25 (by norm_num))
    (wordE true 0 (0 + 6) 25 (commits h)) (1055113 - 6) (2 ^ 15 - 1 + 6)) := by
  show decDB '' {U : Tup E2 (0 + 6) | DegLE (2 ^ 15 - 1 + 6) U ∧
    1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (commits h))).card} = _
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]

/-- **The list bound** `L₀ = 2527`. -/
theorem ballDB_card (h : List Ev) : (ballDB h).Finite ∧ (ballDB h).ncard ≤ 2527 := by
  rw [ballDB_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- **Every stack in the shape-B level-0 ball takes `Subfield32.low` values everywhere**
(unconditional on the adversary's commitment, because `laneVal true` maps packed `u32` lanes into `Subfield32.low`). -/
theorem ballDB_mem_low {h : List Ev} {q : Stack} (hq : q ∈ ballDB h) (x : ℕ) :
    q x ∈ Lvm6.Subfield32.low := by
  rw [ballDB_eq] at hq
  obtain ⟨U, hU, rfl⟩ := hq
  rw [Finset.mem_coe, mem_tupleList] at hU
  obtain ⟨hdeg, hag⟩ := hU
  exact Lvm6.Tower32.lowMsgF_re_mem_low_of_agree (by norm_num : 15 ≤ 32)
    (U fun i ↦ x.testBit (15 + i)) (hdeg _)
    (fun p : Fin (2 ^ 25) ↦ Lvm6.Subfield32.point p)
    (fun p q hpq ↦ Fin.ext (ofBits_injOn (lt_of_lt_of_le p.isLt (by norm_num))
      (lt_of_lt_of_le q.isLt (by norm_num)) hpq))
    (fun p ↦ Lvm6.Subfield32.point_mem (lt_of_lt_of_le p.isLt (by norm_num)))
    (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (commits h)))
    (by norm_num at hag ⊢; omega)
    (fun p hp ↦ by
      rw [mem_agree] at hp
      have hpe := hp (fun i ↦ x.testBit (15 + i))
      rw [show domE 25 (by norm_num) p = algebraMap K E2 (Lvm6.Subfield32.point p) from rfl] at hpe
      obtain ⟨a, ha, hw⟩ := wordE_true_mem_low 0 (0 + 6) 25 (commits h) (fun i ↦ x.testBit (15 + i)) p
      exact ⟨a, ha, hpe.trans hw⟩)
    (fun i ↦ x.testBit i)

/-- **The candidate seam at shape B (`L₀ = 2527`).** -/
noncomputable def IDB : OpeningIface where
  cands := candsDB
  pinned := pinnedDB
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsDB_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballDB
  L₀ := 2527
  ball_card h _ := ballDB_card h
  ball_append h l hp := ballDB_append hp.1.1 l
  cands_append h l hp := candsDB_append hp.1 l
  cands_sub _ _ hq := hq.1

end Lvm6.Subfield32.Deployed
