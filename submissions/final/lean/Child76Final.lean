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
private theorem lane4E2_eq (π : ByteArray) (r : RowsF) (k s : ℕ) :
    lane4E2 ((r.dec π).getD k []) s = FE2.toE2 (laneF false π r r.os[k]? s) :=
  laneVal_eq false π r k s
private theorem fv4KStd_eq (rs : List RndF) (ps : Fin 20 → Fin (2 ^ 20)) (π : ByteArray) (r : RowsF)
    (k : Fin 20) (p : ℕ) (hp : (ps k : ℕ) = p) :
    fv4KStd lane4E2 20 6 (by norm_num) (rs.map RndF.dec) ps (r.dec π) k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) 6 rs (laneF false π r r.os[(k : ℕ)]?) 0) := by
  unfold fv4KStd Lvm6.Whir.rowAt
  rw [domE_eq 20 (by norm_num) (ps k) p hp,
    foldRowE_eq _ 6 rs _ (laneF false π r r.os[(k : ℕ)]?) (fun v => lane4E2_eq π r k _),
    Lvm6.V.bitsToNat_zero]
theorem wGlueE2Std_2L_eq (w : WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x))
    (o : TailOut2 E2 14 31 (2 ^ 22))
    (zv : List FE2) (hz1 : o.z = gv ((zv.take 15).map FE2.toE2)) (hz2 : o.z' = gv ((zv.drop 15).map FE2.toE2))
    (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin 31, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (wGlueE2Std_2L 9 6 14 31 22 w o).2 (x.map FE2.toE2) =
      FE2.toE2 (glue76 φ (zv.take 15) (zv.drop 15) lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * eqL o.z (x.map FE2.toE2) +
    o.lam ^ 2 * eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin 31, o.lam ^ ((k : ℕ) + 3) * colL 15 (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin 31, colL 15 (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF 15 (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF 15 (pk k) (by decide) x]
  have hsum : ∑ k : Fin 31, FE2.toE2 lam ^ ((k : ℕ) + 3) * FE2.toE2 (colLF 15 (nwF (kOfNat (pk k))) x) =
      FE2.toE2 lam * ∑ k ∈ range 31, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF 15 (nwF (kOfNat (pk k))) x) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF 15 (nwF (kOfNat (pk k))) x)) 31,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [hcol, hlam, hsum, ← (toE2_psum lam (fun k => colLF 15 (nwF (kOfNat (pk k))) x) 31).1]
  rw [hφ, hz1, hz2, ← toE2_eqLF 15 (zv.take 15) x, ← toE2_eqLF 15 (zv.drop 15) x,
    glue76, pow_two, toE2_add', toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_mul']
private theorem finRows76_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRows76 π rs s qv r = true ↔ ∀ k : Fin Ladder.lastStd.Fv.t,
      Ladder.lastStd.fv (rs.map RndF.dec) (fPos Ladder.lastStd.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Ladder.lastStd.Fv.fpoly (s.map FE2.toE2) lane0).eval
          (Ladder.lastStd.Fv.dom (fPos Ladder.lastStd.Fv (qv.map FE2.toE2) k)) := by
  unfold finRows76
  rw [decide_eq_true_iff]
  change (∀ k : Fin 20, _) ↔ ∀ k : Fin 20,
    fv4KStd lane4E2 20 6 (by norm_num) (rs.map RndF.dec)
        (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
      (fpolyE 9 6 (s.map FE2.toE2) lane0).eval
        (domE 20 (by norm_num) (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0) k))
  refine forall_congr' fun k => ?_
  have hp := posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k
  rw [fv4KStd_eq rs _ π r k (posNF 20 6 qv k) hp,
    domE_eq 20 (by norm_num) _ _ hp,
    fpolyEval_eq 9 6 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩
theorem tw_fin4 (w : WtE.Wt (0 + 6)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 9 6 w φ) :
    TwinF id (finPS WtE chalE2T Ladder.lastStd.Fv Ladder.lastStd.Tf Ladder.lastStd.Tq Ladder.lastStd.i 6
      Ladder.lastStd.fv Ladder.lastStd.chk w (FE2.toE2 σ)) (fin76 φ σ) := by
  unfold finPS fin76
  have hrds : roundsPT chalE2T Ladder.lastStd.Tf 6 = Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 6 :=
    Packed674.Unified.roundsPT_eq_roundsP 16 (by decide) 6
  have hgrp : chalE2T.grpT Ladder.lastStd.Tq Ladder.lastStd.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 :=
    Lvm6.grp6T_two_pow (g := 20) (by decide) 3
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (fPos Ladder.lastStd.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 20 6 20 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k)
  rw [hrds, hgrp]
  refine tw_bind (tw_rounds 16 6) fun rs => tw_bind (Lvm6.V.tw_readFs 518) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grp 20 3) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 20 6 20 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRows76 π rs s qv r = true
  · rw [ite_eq_left hok, ite_eq_left ((finRows76_iff π rs s qv r).mp hok)]
    exact tw_sumP 2 (wFolds WtE 6 (rs.map RndF.dec) w).2
      (mleL (msgOf 9 (s.map FE2.toE2)))
      (fun y => φ (alphasF 6 rs ++ y)) (mleLF 9 s) (wFolds_val 6 rs w φ (MA_le 6 9 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 9 s x).symm) 9 [] (foldsCF 6 rs σ) [] _ rfl (foldsC_eq 6 rs σ) π tr
  · rw [ite_eq_right hok, ite_eq_right (fun h => hok ((finRows76_iff π rs s qv r).mpr h)), Lvm6.V.replayP_fail]
    exact Option.Rel.none
end Trial.Entry.Child76.Refine
