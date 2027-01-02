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
noncomputable section
def weight (cl : StackClaim6) : WtE.Wt (0 + 7) :=
  ⟨15, fun y => cl.1 ((padN 22 y).drop 7 ++ (padN 22 y).take 7)⟩
theorem eqPt_rot22 (b p : List E2) (hb : b.length = 22) (hp : p.length = 22) :
    eqPt b (p.drop 7 ++ p.take 7) = eqPt (b.drop 15 ++ b.take 15) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 15 b]
  conv_rhs => rw [← List.take_append_drop 7 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]
theorem MA_weight (cl : StackClaim6) (hcl : cl.Multiaffine 22) : MA 22 (weight cl).2 := by
  have hfun : (weight cl).2 = fun y => ∑ x : Fin (2 ^ 22), cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 15 ++ (boolPt 22 x).take 15) (padN 22 y) := by
    funext y
    show cl.1 ((padN 22 y).drop 7 ++ (padN 22 y).take 7) = _
    have hl : ((padN 22 y).drop 7 ++ (padN 22 y).take 7).length = 22 := by simp [padN]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eqPt_rot22 _ _ (by simp [boolPt]) (by simp [padN])]
  rw [hfun]
  refine MA_sum _ _ fun x _ => MA_mul_const _ ?_
  have hlen : ((boolPt 22 x).drop 15 ++ (boolPt 22 x).take 15).length = 22 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 22 x).drop 15 ++ (boolPt 22 x).take 15)
  rwa [hlen] at this
end
theorem tw_commit76 :
    TwinP (fun cs => ∀ c ∈ cs, c.dec.Multiaffine 22) (List.map FClaim.dec) (commit4 97) (commit76) := by
  unfold commit4 commit76
  rw [Packed674.Unified.draws4E2_eq_drawsE2]
  refine tw_bindG (tw_commit 22 97) fun _ => ?_
  refine twP_bind (Packed674.Unified.twP_draws 44) fun zv hzv => ?_
  refine tw_bindG tw_e2Read fun y1 => tw_bindG tw_e2Read fun y2 => ?_
  refine twP_pure ?_ ?_
  · simp only [List.map_cons, List.map_nil, pcF_dec, pcDec, List.map_take, List.map_drop]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [pcF_dec]; exact multiaffine_eqPt22 _ (by simp [hzv]) _
    · rw [pcF_dec]; exact multiaffine_eqPt22 _ (by simp [hzv]) _
theorem lane_eq (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Ladder.lane ((r.dec π).getD k []) s = FE2.toE2 (lane76 π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    unfold Ladder.lane lane76 lane4KContig
    split_ifs <;> simp
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((Lvm.Replay.bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    unfold Ladder.lane lane76
    simp only
    split_ifs
    · rw [lane4KContig,ite_eq_left (by omega),toE2_ofK',toBF64_rowWordF]
    · exact toE2_zero'.symm
    · rw [lane4KContig,ite_eq_left (by omega),toE2_ofK',toBF64_rowWordF]
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at *
      rw [lane4KContig,ite_eq_left (by omega),toE2_ofK',toBF64_rowWordF]
    · exact toE2_zero'.symm
end Trial.Entry.Child76.Refine
