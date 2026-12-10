-- New for H6 (shape B, helper L3): the computable twin of shape B's opening `Lvm6WOBOpen.whirPB` (L2's B opening
-- seam): level 0 folds five lane bits at height 22 (`P17B`'s level 0, the 64-word row read by `laneVal true`),
-- levels 1–3 are `P17H`'s (`tw_LG1`, `Lvm6FVTwin`).
import Lvm6FVTwin
import Lvm6WOBOpen

/-!
# Fast twin: the shape-B opening

* `ladB_lit` (`ladB` as literal levels, `rfl`); `padFB` (`padDB` in the word field), `padDB_map`.
* **`fWhirPB`**, **`tw_whirPBw`** (hypothesis `MA 23 (w₀B (clDec f v)).2`), **`tw_whirPB`** (from S's
  `Multiaffine 23` of the decoded claim, by L2's `MA_w₀B`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.ladB = .mid Lvm6.midB0L (.mid Lvm6.midB1 (.mid Lvm6.midB2 (.fin Lvm6.finB))) := rfl

/-- The first 23 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 23 => y.getD i 0

theorem padDB_map (x : List FE2) : Whir.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Whir.padDB, padFB]) fun i _ _ => by
    simp only [Whir.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

/-- **The final level at `P17B`** as its literal `finEOfI` row (`finB_eq`: index 3, `κ = 6`, `ℓ = 4`, `2^20`
positions, `kq = 2`, 17 openings, 6 positions a draw, query grind 17). -/
noncomputable abbrev finLitB : Whir.FinLv E2 Whir.WtE (2 ^ 20) 4 :=
  Whir.finEOfI Lvm6.Params17B.levels 3 6 4 20 2 16 6 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `finRowsOKH 20 6 16 6` is the final level's row check at `P17B`. -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKH 20 6 16 6 π rs s qv r = true ↔ ∀ k : Fin finLitB.Fv.t,
      finLitB.fv (rs.map RndF.dec) (Whir.fPos finLitB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLitB.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLitB.Fv.dom (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKH
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 20 6 3 16 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 20 4 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 20 6 3 16 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 6 4 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 20 (by norm_num) (Whir.posE2 20 6 3 16 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 20 4 (by norm_num) rs _ (r.dec π) k (posNF 20 6 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 20 (by norm_num) _ _ hp,
    fpolyEvalG_eq 6 4 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** is a twin of `finB`'s program. -/
theorem tw_finB (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 6 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.fin Lvm6.finB) w (FE2.toE2 σ)) (fFinH 10 22 3 20 6 16 2 6 φ σ) := by
  rw [Lvm6.finB_eq, Whir.ladP]
  unfold Whir.finP fFinH
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 20 6 16 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 20 6 3 16 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 10 4) fun rs => tw_bind (tw_readFs 68) fun s => tw_bind (tw_grp 22 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 3 (posListF 20 6 16 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKH 20 6 16 6 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 4 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 6 (s.map FE2.toE2)))
      (fun y => φ (alphasF 4 rs ++ y)) (mleLF 6 s) (wFolds_val 4 rs w φ (MA_le 4 6 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 6 s x).symm) 6 [] (foldsCF 4 rs σ) [] _ rfl (foldsC_eq 4 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- Levels 2… of the `P17B` ladder have the fast twin. -/
theorem tw_LB2 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 10 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Lvm6.midB2 (.fin Lvm6.finB)) w (FE2.toE2 σ))
      (fMid 19 2 9 4 21 20 3 20 6 21 false (fFinH 10 22 3 20 6 16 2 6) φ σ) := by
  rw [Lvm6.midB2_eq]
  exact tw_midL 19 _ 2 9 4 21 6 4 20 3 20 6 21 (10329 - 4) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_finB w φ σ hw

/-- Levels 1… of the `P17B` ladder have the fast twin. -/
theorem tw_LB1 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 14 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Lvm6.midB1 (.mid Lvm6.midB2 (.fin Lvm6.finB))) w (FE2.toE2 σ))
      (fMid 19 1 13 4 22 21 5 27 5 22 false
        (fMid 19 2 9 4 21 20 3 20 6 21 false (fFinH 10 22 3 20 6 16 2 6)) φ σ) := by
  rw [Lvm6.midB1_eq]
  exact tw_midL 19 _ 1 13 4 22 10 4 21 5 27 5 22 (50582 - 4) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LB2 w φ σ hw

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
five lane bits, as `w₀B`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid 19 0 17 5 23 22 8 43 5 22 true
    (fMid 19 1 13 4 22 21 5 27 5 22 false
      (fMid 19 2 9 4 21 20 3 20 6 21 false (fFinH 10 22 3 20 6 16 2 6)))
    (fun y => f ((padFB y).drop 5 ++ (padFB y).take 5)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 23 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 23 (Whir.w₀B (clDec f v)).2) :
    TwinF id (Whir.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Whir.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padFB y).drop 5 ++ (padFB y).take 5)) x) := fun x => by
    show FE2.toE2 (f (((Whir.padDB (x.map FE2.toE2)).drop 5 ++
      (Whir.padDB (x.map FE2.toE2)).take 5).map FE2.ofE2)) = _
    rw [padDB_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Whir.whirPB
  rw [ladB_lit, Lvm6.midB0L_eq]
  exact tw_midL 19 _ 0 17 5 23 14 4 22 8 43 5 22 (270996 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LB1 (Whir.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Whir.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Whir.MA_w₀B c.dec hcl)

end Lvm6.V
