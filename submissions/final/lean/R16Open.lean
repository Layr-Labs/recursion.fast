-- #229 word-field correspondence with H19's seven-fold row and 7/4/4/4 ladder.
import R15Bridge
import Lvm6VTwO2
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir (bitsToNat)

-- Define reversal on arbitrary row lengths, including short and missing rows.
-- The dynamic width comes from the checked opening. At level 0 the width is 128.
theorem revWord19 (a : List K) (s : Nat) :
    a.reverse.getD s 0 = a.getD (if s < a.length then a.length - 1 - s else a.length) 0 := by
  by_cases hs : s < a.length
  · have hr : s < a.reverse.length := by simpa using hs
    have hi : a.length - 1 - s < a.length := by omega
    rw [if_pos hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_reverse]
  · rw [if_neg hs, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hs),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl]
@[inline] def laneF19 (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (if s < r.wd then r.wd-1-s else r.wd))
      else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

theorem laneVal_eq19 (z : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Whir.H19.laneRow z ((r.dec π).getD k []) s = FE2.toE2 (laneF19 z π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · show algebraMap K E2 (([] : List K).getD s 0) = FE2.toE2 0
      rw [List.getD_nil, map_zero]
      rfl
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · show algebraMap K E2 _ = FE2.toE2 (FE2.ofK _)
      simp only [revWord19, length_padRowOf, toE2_ofK', toBF64_rowWordF]
theorem valsE_eq19 (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (hκ : κ < 20) (hℓ : ℓ ≤ 8) {t : ℕ}
    (rs : List RndF) (hi : List FE2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t)
    (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Whir.H19.laneRow z (Whir.rowAt rows k) s = FE2.toE2 (lane s)) :
    Whir.H19.valsE z h ℓ κ hh (rs.map RndF.dec) (hi.map FE2.toE2) ps rows k =
      FE2.toE2 (valAtF κ ℓ rs hi p lane) := by
  unfold Whir.H19.valsE
  simp only [valAtF]
  rw [domE_eq h hh (ps k) p hp, highEval_eq κ ℓ hκ hℓ, foldRowE_eq _ ℓ rs _ lane (fun v => hl _),
    bitsToNat_zero, toE2_sub']

theorem fvE_eq19 (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List RndF) (ps : Fin t → Fin (2 ^ h))
    (rows : List (List K)) (k : Fin t) (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Whir.H19.laneRow z (Whir.rowAt rows k) s = FE2.toE2 (lane s)) :
    Whir.H19.fvE z h ℓ hh (rs.map RndF.dec) ps rows k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) ℓ rs lane 0) := by
  unfold Whir.H19.fvE
  rw [domE_eq h hh (ps k) p hp, foldRowE_eq _ ℓ rs _ lane (fun v => hl _), bitsToNat_zero]
/-- A mid level's values at its `t` positions. -/
def valsMidF19 (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtF κ ℓ rs hi (posNF h c qv k) (laneF19 z π r r.os[(k : ℕ)]?)
def fMid6519 (gOd i ko ℓ h h' kq t c gQ wd : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 ℓ) fun rs =>
  VF.bind (fTail ℓ h' wd i gOd ko gQ kq (posListF h c t) (valsMidF19 z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

/-- **A level with a next one**: from a fast form of an admitted weight, and the next level's twin. -/
theorem tw_mid19 (gOd i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.Lad E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladP Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladP Whir.chalE2
      (.mid (Whir.H19.midE gOd i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w (FE2.toE2 σ))
      (fMid6519 gOd i ko ℓ h h' kq t c gQ (2 ^ (ℓ' + 1)) z frest φ σ) := by
  rw [Whir.ladP]
  unfold fMid6519
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.H19.midE gOd i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds 10 ℓ) fun rs => tw_bind (tw_tail _ h' (2 ^ (ℓ' + 1)) i gOd gQ _ (posListF h c t) hps
    (valsMidF19 z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF19, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq19 z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq19 z π r k s)
  · refine ladP_claim ?_ (hrest _ _ _ ⟨Whir.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x
noncomputable abbrev finLit19 : Whir.FinLv E2 Whir.WtE (2 ^ 13) 5 :=
  Whir.H19.finE 7 5 13 4 43 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

def finRowsOK19 (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 43, foldRowF (FE2.ofK (kOfNat (posNF 13 9 qv k))) 5 rs (laneF19 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF 7 5 s (nwF (kOfNat (posNF 13 9 qv k))))

theorem finRowsOK_iffL19 (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOK19 π rs s qv r = true ↔ ∀ k : Fin finLit19.Fv.t,
      finLit19.fv (rs.map RndF.dec) (Whir.fPos finLit19.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLit19.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLit19.Fv.dom (Whir.fPos finLit19.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOK19
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 13 9 5 43 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.H19.fvE false 13 5 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 13 9 5 43 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 7 5 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 13 (by norm_num) (Whir.posE2 13 9 5 43 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq19 false 13 5 (by norm_num) rs _ (r.dec π) k (posNF 13 9 qv k) hp _
    (fun s => laneVal_eq19 false π r k s), domE_eq 13 (by norm_num) _ _ hp,
    fpolyEval_eq 7 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

def fFin19 (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 5) fun rs => VF.bind (fE2Reads 133) fun s => VF.bind (fGrp 12 4) fun qv =>
  VF.bind (fQuery 2 (posListF 13 9 43 qv)) fun r => fun π tr =>
    if finRowsOK19 π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLF 7 s) 7 [] (foldsCF 5 rs σ) π tr
    else none

theorem tw_fin19 (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 7 5 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) w (FE2.toE2 σ)) (fFin19 φ σ) := by
  rw [Whir.H19.finD_eq, Whir.ladP]
  unfold Whir.finP fFin19
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLit19.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 13 9 43 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 13 9 5 43 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 10 5) fun rs => tw_bind (tw_readFs 133) fun s => tw_bind (tw_grp 12 4) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 13 9 43 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOK19 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOK_iffL19 π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 5 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 7 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 7 s) (wFolds_val 5 rs w φ (MA_le 5 7 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 7 s x).symm) 7 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOK_iffL19 π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

theorem tw_L119 (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 12 5 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Whir.H19.mid1 (.fin Whir.H19.finD)) w
      (FE2.toE2 σ))
      (fMid6519 12 1 11 5 15 13 9 80 8 13 64 false fFin19 φ σ) := by
  rw [Whir.H19.mid1_eq]
  exact tw_mid19 12 1 11 5 15 7 5 13 9 80 8 13 (1234 - 5) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.fin Whir.H19.finD) fFin19 tw_fin19 w φ σ hw

def fWhir19 (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid6519 13 0 16 7 18 15 33 233 7 14 64 true
    (fMid6519 12 1 11 5 15 13 9 80 8 13 64 false fFin19)
    (fun y => f ((padF y).drop 7 ++ (padF y).take 7)) v

/-- **`fWhir19` is a fast twin of W1's deployed opening `whirP`**, for a claim whose level-0 table `w₀` (the
weight read on the first 24 entries, zero-padded, rotated) is affine in each of its 24 variables (`wokE`'s `MA`;
`Whir.MA_w₀` gives it from S's `Multiaffine 24`). -/
theorem tw_whirPw19 (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 24 (Whir.H19.w₀ (clDec f v)).2) :
    TwinF id (Whir.H19.whirP (clDec f v)) (fWhir19 f v) := by
  have hval : ∀ x : List FE2, (Whir.H19.w₀ (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padF y).drop 7 ++ (padF y).take 7)) x) := fun x => by
    show FE2.toE2 (f (((Whir.H19.padD (x.map FE2.toE2)).drop 7 ++
      (Whir.H19.padD (x.map FE2.toE2)).take 7).map FE2.ofE2)) = _
    rw [show Whir.H19.padD (x.map FE2.toE2) = (padF x).map FE2.toE2 from padD_map x]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Whir.H19.whirP Whir.H19.ladD
  rw [Whir.H19.mid0_eq]
  exact tw_mid19 13 0 16 7 18 12 5 15 33 233 7 14 (12019 - 5) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_L119 (Whir.H19.w₀ (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhir19` is a fast twin of W1's deployed opening `whirP`**, for a claim whose weight is affine in each
of its 24 variables (in `w₀`'s rotated order; `whirSpecD`'s hypothesis). -/
theorem tw_whirP19 (f : List FE2 → FE2) (v : FE2)
    (hma : Whir.MA 24 fun y => (clDec f v).1 (y.drop 7 ++ y.take 7)) :
    TwinF id (Whir.H19.whirP (clDec f v)) (fWhir19 f v) :=
  tw_whirPw19 f v (MA_ofFn_getD' 24 _ hma)

#print axioms laneVal_eq19
#print axioms tw_whirP19
end Lvm6.V
