-- Shape B (3-level rate-jump WHIR): the computable twin of shape B's opening `Lvm6WOBOpen.whirPB` (`ladPB` over
-- `ladB`: 3 levels of fold 5, next commitment width `64`, final level with bind `.B` after `E(261)` and 8 tail
-- sumcheck rounds).
import Lvm6FVTwin
import Lvm6WOBOpen

/-!
# Fast twin: the shape-B opening

* `ladB_lit` (`ladB` as literal 3-level ladder, `rfl`); `padFB` (`padDB` in the word field), `padDB_map`.
* `fMidW`, `tw_midLW` (next commitment row width `wd'` as a parameter, over `Whir.ladPB`).
* `finRowsOKW`, `fFinBW` (fold `ℓ`, residual `τ`, final-level bind `fSep` after `fE2Reads`), `tw_finB`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.ladB = .mid Lvm6.midB0L (.mid Lvm6.midB1 (.fin Lvm6.finB)) := rfl

/-- The first 23 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 23 => y.getD i 0

theorem padDB_map (x : List FE2) : Whir.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Whir.padDB, padFB]) fun i _ _ => by
    simp only [Whir.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPB_claim {n ℓ : ℕ} {lad : Whir.Lad E2 Whir.WtE n ℓ} {w : Whir.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 lad w s') fp) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 lad w s) fp := h ▸ H

/-- Fast mid level with next commitment row width `wd'` as a parameter (`fMid` generalized beyond `32`). -/
def fMidW (gF gOd wd' i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs =>
  VF.bind (fTail ℓ h' wd' i gOd ko gQ kq (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

/-- A mid level with next commitment width `wd'` in `ladPB` has the fast twin `fMidW`. -/
theorem tw_midLW (gF gOd wd' : ℕ) (pl : Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.Lad E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2
      (.mid (Whir.midEOfW gF gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidW gF gOd wd' i ko ℓ h h' kq t c gQ z frest φ σ) := by
  rw [Whir.ladPB]
  unfold fMidW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midEOfW gF gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds gF ℓ) fun rs => tw_bind (tw_tail _ h' wd' i gOd gQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladPB_claim ?_ (hrest _ _ _ ⟨Whir.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-- Final-level row check with fold `ℓ` and residual `τ`. -/
def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ ℓ s (nwF (kOfNat (posNF h c qv k))))

/-- Fast final level with fold `ℓ`, residual `τ`, and a Fiat–Shamir bind `fSep` after reading the final scalars. -/
def fFinBW (gF gQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrp gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (mleLF τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

/-- **The final level at `P17B`** as its literal `finEOfIG` row (`finB_eq`: fold grind 12, index 2, `κ = 8`, `ℓ = 5`,
`2^22` positions, `kq = 2`, 15 openings, 5 positions a draw, query grind 25). -/
noncomputable abbrev finLitB : Whir.FinLv E2 Whir.WtE (2 ^ 22) 5 :=
  Whir.finEOfIG 12 Lvm6.Params17B.levels 2 8 5 22 2 15 5 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `finRowsOKW 5 22 5 15 8` is the final level's row check at `P17B`. -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 5 22 5 15 8 π rs s qv r = true ↔ ∀ k : Fin finLitB.Fv.t,
      finLitB.fv (rs.map RndF.dec) (Whir.fPos finLitB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLitB.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLitB.Fv.dom (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 22 5 3 15 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 22 5 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 22 5 3 15 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 8 5 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 22 (by norm_num) (Whir.posE2 22 5 3 15 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 22 5 (by norm_num) rs _ (r.dec π) k (posNF 22 5 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 22 (by norm_num) _ _ hp,
    fpolyEvalG_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** is a twin of `finB`'s `ladPB` program. -/
theorem tw_finB (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 (.fin Lvm6.finB) w (FE2.toE2 σ))
      (fFinBW 12 25 2 5 22 5 15 2 8 φ σ) := by
  rw [Lvm6.finB_eq, Whir.ladPB]
  unfold Whir.finPB fFinBW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 22 5 15 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 22 5 3 15 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 12 5) fun rs => tw_bind (tw_readFs 261) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grp 25 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 22 5 15 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 5 22 5 15 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 5 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- Levels 1… of the `P17B` ladder have the fast twin. -/
theorem tw_LB1 (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 5 w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 (.mid Lvm6.midB1 (.fin Lvm6.finB)) w (FE2.toE2 σ))
      (fMidW 11 23 64 1 12 5 23 22 4 21 5 24 false (fFinBW 12 25 2 5 22 5 15 2 8) φ σ) := by
  rw [Lvm6.midB1_eq]
  exact tw_midLW 11 23 64 _ 1 12 5 23 8 5 22 4 21 5 24 (35623 - 5) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
five lane bits, as `w₀B`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidW 10 22 64 0 17 5 24 23 6 35 5 24 true
    (fMidW 11 23 64 1 12 5 23 22 4 21 5 24 false (fFinBW 12 25 2 5 22 5 15 2 8))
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
  exact tw_midLW 10 22 64 _ 0 17 5 24 13 5 23 6 35 5 24 (269208 - 5) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LB1 (Whir.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Whir.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Whir.MA_w₀B c.dec hcl)

end Lvm6.V
