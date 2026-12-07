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

/-- **`ladB` with literal level parameters** (level 0: `ko = 17`, five lane bits, height 22; levels 1–3 `P17H`'s). -/
theorem ladB_lit : Lvm6.ladB = .mid (Whir.midEOf 18 Lvm6.Params17B.levels 0 17 5 23 14 4 21 8 43 5 22 (191450 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (.mid Whir.midG1 (.mid Whir.midG2 (.fin Whir.finG))) := rfl

/-- The first 23 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 23 => y.getD i 0

theorem padDB_map (x : List FE2) : Whir.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Whir.padDB, padFB]) fun i _ _ => by
    simp only [Whir.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
five lane bits, as `w₀B`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid 18 0 17 5 23 21 8 43 5 22 true
    (fMid 18 1 13 4 21 20 5 31 6 22 false
      (fMid 18 2 9 4 20 19 3 22 6 21 false (fFinH 10 18 3 19 6 18 2 6)))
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
  rw [ladB_lit]
  exact tw_midL 18 _ 0 17 5 23 14 4 21 8 43 5 22 (191450 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LG1 (Whir.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Whir.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Whir.MA_w₀B c.dec hcl)

end Lvm6.V
