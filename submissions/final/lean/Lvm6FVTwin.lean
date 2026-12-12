-- New for P17H (LEAN stream, V goal 2): the fast opening at the final shape `P17H` is a twin of the opening
-- program `whirPG` (`tw_mid` over PARAM's list `pl`, the final level at `(h, c, t, gQ) = (18, 7, 15, 22)`).
import Lvm6P17FV
import Lvm6WhirProgG

/-!
# The opening at `P17H` in the word field

* **`tw_midL`**: `tw_mid` at a level of PARAM's list `pl` and OOD grind `gOd` (`midEOf gOd pl`; H7: the OOD grind is a
  parameter, 18 at `P17H`/B).
* `finRowsOKG_iffL`, **`tw_finG`**: the final level `finG` (`finEOf Params17G.levels 2 4 18 2 15 7 22`) against
  `fFinG 10 22 18 7 15 2`.
* `fWhirF'` (the ladder over `fMid`), **`fWhirF_eq : fWhirF = fWhirF'`**, `tw_LG1` … `tw_LG3`.
* **`tw_whirPGw`**, **`tw_whirPG`**: `fWhirF` is a fast twin of `whirPG`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir (bitsToNat)

/-- **A level with a next one at PARAM's list `pl`** (`tw_mid`'s proof; the program does not read `pl`). -/
theorem tw_midL (gOd : ℕ) (pl : Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.Lad E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladP Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladP Whir.chalE2
      (.mid (Whir.midEOf gOd pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMid gOd i ko ℓ h h' kq t c gQ z frest φ σ) := by
  rw [Whir.ladP]
  unfold fMid
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midEOf gOd pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds 10 ℓ) fun rs => tw_bind (tw_tail _ h' 32 i gOd gQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladP_claim ?_ (hrest _ _ _ ⟨Whir.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-! ## The final level at `P17H` (H3: level 3, a residual of 6 variables) -/

/-- **`fpolyEvalG τ` is the final polynomial's value** (`fpolyEval_eq` with the novel basis to `τ ≤ 20` bits). -/
theorem fpolyEvalG_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Whir.fpolyE κ ℓ (s.map FE2.toE2) Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalG κ ℓ s (nwF a)) := by
  show (Whir.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Whir.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalG_def, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv κ) _ _
            (fun u => by rw [LeanVM.Protocol.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Whir.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Whir.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < 2 ^ κ := Finset.mem_range.mp hj
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, LeanVM.Protocol.Whir.eval_novel,
    novN_eq a j κ hκ.le hjk]

/-- **The final level at `P17H`** as its literal `finEOfI` row (`Whir.finG_eq`: index 3, `κ = 6`, `ℓ = 4`, `2^19`
positions, `kq = 2`, 18 openings, 6 positions a draw, query grind 18). -/
noncomputable abbrev finLitG : Whir.FinLv E2 Whir.WtE (2 ^ 19) 4 :=
  Whir.finEOfI Lvm6.Params17H.levels 3 6 4 19 2 18 6 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `finRowsOKH 19 6 18 6` is the final level's row check at `P17H`. -/
theorem finRowsOKG_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKH 19 6 18 6 π rs s qv r = true ↔ ∀ k : Fin finLitG.Fv.t,
      finLitG.fv (rs.map RndF.dec) (Whir.fPos finLitG.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLitG.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLitG.Fv.dom (Whir.fPos finLitG.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKH
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 19 6 3 18 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 19 4 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 19 6 3 18 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 6 4 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 19 (by norm_num) (Whir.posE2 19 6 3 18 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 19 4 (by norm_num) rs _ (r.dec π) k (posNF 19 6 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 19 (by norm_num) _ _ hp,
    fpolyEvalG_eq 6 4 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17H`** is a twin of `finG`'s program. -/
theorem tw_finG (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 6 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.fin Whir.finG) w (FE2.toE2 σ)) (fFinH 10 18 3 19 6 18 2 6 φ σ) := by
  rw [Whir.finG_eq, Whir.ladP]
  unfold Whir.finP fFinH
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLitG.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 19 6 18 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 19 6 3 18 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 10 4) fun rs => tw_bind (tw_readFs 68) fun s => tw_bind (tw_grp 18 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 3 (posListF 19 6 18 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKH 19 6 18 6 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKG_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 4 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 6 (s.map FE2.toE2)))
      (fun y => φ (alphasF 4 rs ++ y)) (mleLF 6 s) (wFolds_val 4 rs w φ (MA_le 4 6 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 6 s x).symm) 6 [] (foldsCF 4 rs σ) [] _ rfl (foldsC_eq 4 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKG_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-! ## The ladder at `P17H` -/

/-- Levels 2… of the `P17H` ladder have the fast twin (`tw_midL` at `midG2`). -/
theorem tw_LG2 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 10 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Whir.midG2 (.fin Whir.finG)) w (FE2.toE2 σ))
      (fMid 18 2 9 4 20 19 3 22 6 21 false (fFinH 10 18 3 19 6 18 2 6) φ σ) := by
  rw [Whir.midG2_eq]
  exact tw_midL 18 _ 2 9 4 20 6 4 19 3 22 6 21 (7261 - 4) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_finG w φ σ hw

/-- Levels 1… of the `P17H` ladder have the fast twin (`tw_midL` at `midG1`). -/
theorem tw_LG1 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 14 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Whir.midG1 (.mid Whir.midG2 (.fin Whir.finG))) w (FE2.toE2 σ))
      (fMid 18 1 13 4 21 20 5 31 6 22 false
        (fMid 18 2 9 4 20 19 3 22 6 21 false (fFinH 10 18 3 19 6 18 2 6)) φ σ) := by
  rw [Whir.midG1_eq]
  exact tw_midL 18 _ 1 13 4 21 10 4 20 5 31 6 22 (35745 - 4) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LG2 w φ σ hw

/-- **The fast opening at `P17H` over `fMid`** (`fWhirF` with `fMidG 10 18` rewritten to `fMid`). -/
def fWhirF' (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid 18 0 17 6 22 21 10 54 5 22 true
    (fMid 18 1 13 4 21 20 5 31 6 22 false
      (fMid 18 2 9 4 20 19 3 22 6 21 false (fFinH 10 18 3 19 6 18 2 6)))
    (fun y => f ((padF y).drop 6 ++ (padF y).take 6)) v

/-- `fWhirF` is `fWhirF'` (`fMidG_P17`, `fMidB_eq`, `fMidH_eq`). -/
theorem fWhirF_eq : fWhirF = fWhirF' := by
  funext f v
  simp only [fWhirF, fWhirF', fMidG_P17, fMidB_eq, fMidH_eq]

/-- **`fWhirF'` is a fast twin of the opening `whirPG` at `P17H`**, for a claim whose level-0 table `w₀` is
affine in each of its 24 variables. -/
theorem tw_whirPGw' (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 24 (Whir.w₀ (clDec f v)).2) :
    TwinF id (Whir.whirPG (clDec f v)) (fWhirF' f v) := by
  have hval : ∀ x : List FE2, (Whir.w₀ (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padF y).drop 6 ++ (padF y).take 6)) x) := fun x => by
    show FE2.toE2 (f (((Whir.padD (x.map FE2.toE2)).drop 6 ++
      (Whir.padD (x.map FE2.toE2)).take 6).map FE2.ofE2)) = _
    rw [padD_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Whir.whirPG Whir.ladG
  rw [Whir.midG0_eq]
  exact tw_midL 18 _ 0 17 6 22 14 4 21 10 54 5 22 (191450 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LG1 (Whir.w₀ (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirF` is a fast twin of the opening `whirPG` at `P17H`** (`w₀`'s form of the hypothesis). -/
theorem tw_whirPGw (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 24 (Whir.w₀ (clDec f v)).2) :
    TwinF id (Whir.whirPG (clDec f v)) (fWhirF f v) := by
  rw [fWhirF_eq]; exact tw_whirPGw' f v hma

/-- **`fWhirF` is a fast twin of the opening `whirPG` at `P17H`**, for a claim whose weight is affine in each of
its 24 variables (in `w₀`'s rotated order). -/
theorem tw_whirPG (f : List FE2 → FE2) (v : FE2)
    (hma : Whir.MA 24 fun y => (clDec f v).1 (y.drop 6 ++ y.take 6)) :
    TwinF id (Whir.whirPG (clDec f v)) (fWhirF f v) :=
  tw_whirPGw f v (MA_ofFn_getD' 24 _ hma)

end Lvm6.V
