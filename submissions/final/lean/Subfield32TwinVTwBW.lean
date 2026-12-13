import Subfield32Spec
import Subfield32TwinVM2W
import Subfield32Good
import Lvm6VTwBW
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

theorem ladB_lit : Lvm6.Subfield32.Deployed.ladder = .mid Lvm6.Subfield32.Deployed.midB0L (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

theorem padDB_map (x : List FE2) : Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Lvm6.Subfield32.Deployed.padDB, padFB]) fun i _ _ => by
    simp only [Lvm6.Subfield32.Deployed.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPB_claim {n ℓ : ℕ} {lad : Lvm6.Whir.Lad E2 Lvm6.Subfield32.Deployed.WtE n ℓ} {w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q lad w s') fp) :
    TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q lad w s) fp := h ▸ H

def fMidW (gOd wd' i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 11 ℓ) fun rs =>
  VF.bind (Lvm6.V.fTailQry ℓ h' wd' i gOd ko gQ kq (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem tw_midLW (gOd wd' : ℕ) (pl : Lvm6.Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Lvm6.Whir.Lad E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q
      (.mid (Lvm6.Subfield32.Deployed.midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidW gOd wd' i ko ℓ h h' kq t c gQ z frest φ σ) := by
  rw [Lvm6.Whir.ladPB]
  unfold fMidW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos
      (Lvm6.Subfield32.Deployed.midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (Lvm6.V.tw_roundsQ 11 ℓ) fun rs => tw_bind (Lvm6.V.tw_tailQry _ h' wd' i gOd gQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladPB_claim ?_ (hrest _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Lvm6.Whir.gluedC (Lvm6.Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ ℓ s (nwF (kOfNat (posNF h c qv k))))

def fFinBW (gF gQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (Lvm6.V.fQueryGroup gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (mleLF τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

noncomputable abbrev finLitB : Lvm6.Whir.FinLv E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 21) 5 :=
  Lvm6.Subfield32.Deployed.finEOfIG 12 Lvm6.Params17B.levels 2 8 5 21 2 16 6 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 5 21 6 16 8 π rs s qv r = true ↔ ∀ k : Fin finLitB.Fv.t,
      finLitB.fv (rs.map RndF.dec) (Lvm6.Whir.fPos finLitB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLitB.Fv.fpoly (s.map FE2.toE2) Lvm6.Whir.lane0).eval
          (finLitB.Fv.dom (Lvm6.Whir.fPos finLitB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 21 6 3 16 (by norm_num) (by norm_num) qv k
  show _ ↔ Lvm6.Subfield32.Deployed.fvE false 21 5 (by norm_num) (rs.map RndF.dec)
      (Lvm6.Whir.posE2 21 6 3 16 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Lvm6.Subfield32.Deployed.fpolyE 8 5 (s.map FE2.toE2) Lvm6.Whir.lane0).eval
      (Lvm6.Subfield32.Deployed.domE 21 (by norm_num) (Lvm6.Whir.posE2 21 6 3 16 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 21 5 (by norm_num) rs _ (r.dec π) k (posNF 21 6 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 21 (by norm_num) _ _ hp,
    fpolyEvalG_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

theorem tw_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q (.fin Lvm6.Subfield32.Deployed.finB) w (FE2.toE2 σ))
      (fFinBW 12 27 2 5 21 6 16 2 8 φ σ) := by
  rw [Lvm6.Subfield32.Deployed.finB_eq, Lvm6.Whir.ladPB]
  unfold Lvm6.Whir.finPB fFinBW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.fPos finLitB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 21 6 16 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 21 6 3 16 (by norm_num) (by norm_num) qv k)
  refine tw_bind (Lvm6.V.tw_roundsQ 12 5) fun rs => tw_bind (Lvm6.V.tw_readFsQ 261) fun s =>
    tw_bind tw_sep fun _ => tw_bind (Lvm6.V.tw_queryGroup 27 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 21 6 16 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 5 21 6 16 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE 5 (rs.map RndF.dec) w).2 (Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

theorem tw_LB1 (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (Lvm6.Whir.ladPB Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2Q (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) w (FE2.toE2 σ))
      (fMidW 22 64 1 12 4 22 21 4 23 5 26 false (fFinBW 12 27 2 5 21 6 16 2 8) φ σ) := by
  rw [Lvm6.Subfield32.Deployed.midB1_eq]
  exact tw_midLW 22 64 _ 1 12 4 22 8 5 21 4 23 5 26 (24777 - 5) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_finB w φ σ hw

def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidW 21 32 0 16 6 23 22 6 35 5 24 true
    (fMidW 22 64 1 12 4 22 21 4 23 5 26 false (fFinBW 12 27 2 5 21 6 16 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Lvm6.Whir.MA 23 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    show FE2.toE2 (f (((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6).map FE2.ofE2)) = _
    rw [padDB_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Lvm6.Subfield32.Deployed.whirPB
  rw [ladB_lit, Lvm6.Subfield32.Deployed.midB0L_eq]
  exact tw_midLW 21 32 _ 0 16 6 23 13 4 22 6 35 5 24 (189758 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LB1 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Lvm6.Subfield32.Deployed.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Lvm6.Subfield32.Deployed.MA_w₀B c.dec hcl)

end Lvm6.Subfield32.Fast
