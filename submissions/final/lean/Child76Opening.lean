import Child76Weight
import Child76Final
import UnifiedRefinement
import UnifiedFast
import Cantor
namespace Trial.Entry.Child76.Refine
open Packed674.Unified
open Trial.Replay (lane76 glue76 finRows76 fin76 open76 commit76 program76)
open Lvm6
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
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
open Lvm (FE2 FK)
open Lvm6.V (VF TwinF TwinP Twin tw_pure tw_bind tw_bindR tw_bindG twP_bind twP_pure tw_guard tw_guardG
  tw_require tw_e2Read tw_e2Reads tw_e2Sample tw_e2Samples tw_sumcheck tw_sumcheckPlain tw_sumcheckPlainL
  tw_packRoundsN tw_gPoint tw_treeProg tw_sep tw_draws tw_grp tw_commit twin_query tw_rounds tw_sumP
  tw_skipRead twin_samples fRead fReadF fE2Reads fE2Sample fE2Samples fSumcheck fPackRoundsN fGPoint
  fTreeProg fSep fDraws fGrp fCommit fQuery fRounds fSumP fSamples
  FClaim SliceF LClaim HeadOutF EndOutF TreeOutF RndF RowsF WRep KClaimF
  pcF pcF_dec pcDec batchF batchF_dec ringOfF ringOfF_dec powHead powHead_iff ansAt decAns map_fe2OfAns
  eqPtF toE2_eqPtF eqLF toE2_eqLF colLF toE2_colLF mleLF toE2_mleLF psum toE2_psum nwF nwF_spec kOfNat
  toBF64_kOfNat highEvalF highEval_eq fpolyEvalF fpolyEval_eq foldRowF foldRowE_eq valAtF valsE_eq
  fvE_eq domE_eq rowWordF toBF64_rowWordF laneF laneVal_eq posNF posListF posE2_val
  foldsCF foldsC_eq alphasF alphasE_map alphasE wFolds_val MA_le WR
  virtF toE2_virtF wBatchF toE2_wBatchF wGF toE2_wGF lineF map_lineF hEvalF toE2_hEvalF yOwnF toE2_yOwnF
  toE2_regSumW toE2_algebraMap toE2_add' toE2_mul' toE2_sub' toE2_one' toE2_zero' toE2_getD toE2_sum
  toE2_sumF toE2_eqAtF toE2_dot toE2_ofK' toE2_rc toE2_eq_iff toE2_arr_getD toE2_optGetD
  coe_tE tE map_bitsF firstWArr firstWArr_dec toKF toKF_dec laneWA map_laneWA z6 z6_length z6_eq
  map_eqKernelAF dot_weightedRef batchWF_outer scD l2D l3D coreD spD)
open Lvm6.V (claimOf6F claimOf6F_dec ringOut6F replayP)
open Lvm6.Inner4Ary.Whir4Ext (tree4Leaf sponge4Pure typed4Pure fTree4Leaf fSponge4Pure fTyped4Pure
  twP_tree4Leaf twP_sponge4Pure twP_typed4Pure lad4PStd mid4KStd finLeaf4Std vals4KStd fv4KStd
  wGlueE2Std_2L hglue_E2Std_2L glueF2 fFin4 finRowsOK4 ofVF twin4_of_twinF)
open private Packed674.Unified.draws4E2_eq_drawsE2 Packed674.Unified.twP_draws
  Packed674.Unified.roundsPT_eq_roundsP Packed674.Unified.padN22_map from UnifiedRefinement
private theorem vals4KStd_eq (rs : List RndF) (hi : List FE2)
    (ps : Fin 31 → Fin (2 ^ 22)) (π : ByteArray) (r : RowsF) (k : Fin 31) (p : ℕ) (hp : (ps k : ℕ) = p) :
    vals4KStd Ladder.lane 22 7 15 (by norm_num)
      (rs.map RndF.dec) (hi.map FE2.toE2) ps (r.dec π) k =
      FE2.toE2 (valAtF 15 7 rs hi p (lane76 π r r.os[(k : ℕ)]?)) := by
  unfold vals4KStd valAtF Lvm6.Whir.rowAt
  rw [domE_eq 22 (by norm_num) (ps k) p hp, highEval_eq 15 7 (by norm_num) (by norm_num),
    foldRowE_eq _ 7 rs _ (lane76 π r r.os[(k : ℕ)]?) (fun v => lane_eq π r k _),
    Lvm6.V.bitsToNat_zero, toE2_sub']
private theorem ood2Split_gv30 (zv : List FE2) (_hzv : zv.length = 30) :
    (ood2Split (Ladder.initial.L) (gv (zv.map FE2.toE2))).1 = gv ((zv.take 15).map FE2.toE2) ∧
    (ood2Split (Ladder.initial.L) (gv (zv.map FE2.toE2))).2 = gv ((zv.drop 15).map FE2.toE2) := by
  constructor
  · funext ⟨i, hi⟩
    have hi14 : i < 15 := hi
    simp [ood2Split, gv, Fin.appendEquiv, List.getD_eq_getElem?_getD, hi14]
  · funext ⟨i, hi⟩
    have hi14 : i < 15 := hi
    change (zv.map FE2.toE2).getD (15 + i) 0 = ((zv.drop 15).map FE2.toE2).getD i 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
theorem tw_open4_mid (pl : PLv) (cl : FClaim) (hma : cl.dec.Multiaffine 22) :
    TwinF id (lad4PStd (mid4KStd Ladder.lane
        (2 ^ 48) (2 ^ 64) (2 ^ 44) (2 ^ 48) foldNeedInner4 128 pl
        14 7 22 9 6 20 6 31 5 (24162 - 6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      Ladder.lastStd (weight cl.dec) cl.dec.2) (open76 cl) := by
  have hWok0 : wokE 15 7 (weight cl.dec) := ⟨rfl, MA_weight cl.dec hma⟩
  have hφ0 : ∀ x : List FE2, (weight cl.dec).2 (x.map FE2.toE2) =
      FE2.toE2 (cl.f ((padF22 x).drop 7 ++ (padF22 x).take 7)) := fun x => by
    show FE2.toE2 (cl.f (((padN 22 (x.map FE2.toE2)).drop 7 ++ (padN 22 (x.map FE2.toE2)).take 7).map FE2.ofE2)) = _
    rw [Packed674.Unified.padN22_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold lad4PStd tailP2_4ary mid4KStd open76
  dsimp only
  rw [show (2 ^ 48 : ℕ) = 2 ^ (64 - 16) by decide,
    show (2 ^ 44 : ℕ) = 2 ^ (64 - 20) by decide,
    Packed674.Unified.roundsPT_eq_roundsP 16 (by decide) 7, Packed674.Unified.draws4E2_eq_drawsE2,
    show chalE2T.grpT (2 ^ (64 - 20)) (tailE2 14 7 22 9 6 20 6 31 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).kq = Lvm6.Whir.chalE2.grp 20 6 from
      Lvm6.grp6T_two_pow (by decide) 6,
    show chalE2T.grpT (2 ^ (64 - 16)) 0 = Lvm6.Whir.chalE2.grp 16 0 from Lvm6.grp6T_two_pow (by decide) 0]
  have hbindAssoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  refine tw_bind (tw_rounds 16 7) fun rs => ?_
  rw [hbindAssoc]; refine tw_bind (Lvm6.V.tw_readFs 7) fun hi => ?_
  rw [hbindAssoc]; refine tw_bind tw_sep fun _ => ?_
  rw [hbindAssoc]; refine tw_bind (tw_commit 20 128) fun _ => ?_
  rw [hbindAssoc]; refine twP_bind (Packed674.Unified.twP_draws 30) fun zv hzv => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y' => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 20 6) fun qv => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 16 0) fun lv => ?_
  set L0 := tailE2 14 7 22 9 6 20 6 31 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hps : (List.ofFn fun k => (qPos L0 (qv.map FE2.toE2) k : ℕ)) = posListF 22 5 31 qv :=
    congrArg List.ofFn (funext fun k => posE2_val 22 5 7 31 (by norm_num) (by norm_num) qv k)
  rw [hps, hbindAssoc]
  refine tw_bindR (twin_query 0 (posListF 22 5 31 qv)) fun π r rows hr tr => ?_
  subst hr
  dsimp only [Bind.bind, VerifierProgram.bind]
  set lam := lv.getD 0 0
  set o : TailOut2 E2 14 31 (2 ^ 22) :=
    ⟨hi.map FE2.toE2, (ood2Split L0 (gv (zv.map FE2.toE2))).1,
      (ood2Split L0 (gv (zv.map FE2.toE2))).2, FE2.toE2 y, FE2.toE2 y',
      qPos L0 (qv.map FE2.toE2), (lv.map FE2.toE2).getD 0 0,
      ∑ k : Fin 31, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
        vals4KStd Ladder.lane 22 7 15 (by norm_num)
          (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k⟩
  have hlam : o.lam = FE2.toE2 lam := (toE2_getD lv 0).symm
  obtain ⟨hz1, hz2⟩ := ood2Split_gv30 zv hzv
  have hcSum : o.cSum = FE2.toE2 (lam * (psum lam (fun k => valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[k]?)) 31).1) := by
    show ∑ k : Fin 31, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) * _ = _
    have hterm : ∀ k : Fin 31,
        ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
          vals4KStd Ladder.lane 22 7 15 (by norm_num)
            (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k =
        FE2.toE2 lam * (FE2.toE2 lam ^ ((k : ℕ) + 2) *
          FE2.toE2 (valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[(k : ℕ)]?))) := fun k => by
      have hv := vals4KStd_eq rs hi (qPos L0 (qv.map FE2.toE2)) π r k
        (posNF 22 5 qv k) (posE2_val 22 5 7 31 (by norm_num) (by norm_num) qv k)
      calc _ = FE2.toE2 lam ^ ((k : ℕ) + 3) *
            FE2.toE2 (valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[(k : ℕ)]?)) :=
            congrArg₂ (· * ·) (congrArg (· ^ ((k : ℕ) + 3)) (toE2_getD lv 0).symm) hv
        _ = _ := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) *
      FE2.toE2 (valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[k]?))) 31,
      toE2_mul', (toE2_psum lam _ 31).1]
  have hσEq : gluedCSum (foldsC 7 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum =
      FE2.toE2 (foldsCF 7 rs cl.v + lam * y + lam * lam * y' +
        lam * (psum lam (fun k => valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[k]?)) 31).1) := by
    unfold gluedCSum
    rw [show cl.dec.2 = FE2.toE2 cl.v from rfl, foldsC_eq 7 rs cl.v, hlam, hcSum, pow_two]
    simp only [toE2_add', toE2_mul']; rfl
  have hwr1 : WR 9 6 (wGlueE2Std_2L 9 6 14 31 22 (wFolds WtE 7 (rs.map RndF.dec) (weight cl.dec)) o)
      (glue76 (fun z => cl.f ((padF22 (alphasF 7 rs ++ z)).drop 7 ++ (padF22 (alphasF 7 rs ++ z)).take 7))
        (zv.take 15) (zv.drop 15) lam (posNF 22 5 qv)) := by
    refine ⟨hglue_E2Std_2L (by norm_num) (weight cl.dec) hWok0 _ o, fun x => ?_⟩
    exact wGlueE2Std_2L_eq _ (fun z => cl.f ((padF22 (alphasF 7 rs ++ z)).drop 7 ++ (padF22 (alphasF 7 rs ++ z)).take 7))
      (fun z => wFolds_val 7 rs (weight cl.dec) _ (MA_le 7 15 (weight cl.dec).2 hWok0.2) hφ0 z)
      o zv hz1 hz2 lam hlam (posNF 22 5 qv) (fun k => posE2_val 22 5 7 31 (by norm_num) (by norm_num) qv k) x
  change Option.Rel _ _ (replayP (finPS WtE chalE2T Ladder.lastStd.Fv Ladder.lastStd.Tf Ladder.lastStd.Tq Ladder.lastStd.i 6
    Ladder.lastStd.fv Ladder.lastStd.chk (wGlueE2Std_2L 9 6 14 31 22 (wFolds WtE 7 (rs.map RndF.dec) (weight cl.dec)) o)
    (gluedCSum (foldsC 7 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum)) _)
  rw [hσEq]
  exact tw_fin4 _ _ _ hwr1 π tr
end Trial.Entry.Child76.Refine
