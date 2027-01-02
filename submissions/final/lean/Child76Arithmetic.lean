import Child76Opening
import Child76Replay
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
open Lvm6.Inner4Ary.Link4
noncomputable def openingHigh (cl : StackClaim6) : VerifierProgram Bool :=
  lad4PStd Ladder.initial Ladder.lastStd (weight cl) cl.2
noncomputable def finishHigh (sl : List SliceClaim) (st : List StackClaim6) : VerifierProgram Bool :=
  Packed674.Unified.batch 17 sl st >>= openingHigh
noncomputable def reductionsHigh (x y : Hdr4) (c0 : List StackClaim6) : VerifierProgram Bool :=
  tree4Leaf y >>= fun t =>
  sponge4Pure true x >>= fun s =>
  typed4Pure true x >>= fun ty =>
  finishHigh (slices t s) (claims c0 t s ty)
noncomputable def programHigh (x y : Hdr4) : VerifierProgram Bool :=
  commit4 97 >>= reductionsHigh x y
theorem twin (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x y : Hdr4) :
    Twin4 Eq (programHigh x y) (ofVF (program76 x y)) := by
  refine twin4_of_twinF ?_
  unfold programHigh reductionsHigh program76 finishHigh
  refine twP_bind tw_commit76 fun c0 hc0 => ?_
  refine twP_bind (twP_tree4Leaf y) fun t ⟨lt,mt⟩ => ?_
  refine twP_bind (twP_sponge4Pure true x) fun s ⟨ls,ms⟩ => ?_
  refine twP_bind (twP_typed4Pure hSL hSP true x) fun ty my => ?_
  have hst : ∀ c ∈ c0 ++ t.2.map (extendF true) ++ (s.2 ++ ty).map (extendF false),
      c.dec.Multiaffine 22 := by
    intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
    · exact hc0 c h
    · rw [extendF_dec]; exact extend_multiaffine 21 true _ (mt d hd)
    · rw [extendF_dec]; exact extend_multiaffine 21 false _ (hd.elim (ms d) (my d))
  have hb := tw_batch [sliceF true t.1,sliceF false s.1] _ (by simp [sliceF,lt,ls]) rfl hst
  simp only [List.map_cons, List.map_nil, sliceF_dec, List.map_append, List.map_map,
    Function.comp_def, extendF_dec] at hb
  simp only [slices, claims, List.map_append, List.map_map, Function.comp_def]
  refine twP_bind hb fun cl hcl => ?_
  exact tw_open4_mid Ladder.params.levels cl hcl
open Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open Packed674.Unified.Terminal
def ArithmeticHigh (M : Mem) (h : Header) : Prop :=
  ∀ vs, Events M Replay.plan Auth.openings levels76 (wsOf M) ⟨2,1,0,[],0⟩ 0 active vs →
    V.replay (programHigh (nodeHeader h) (treeHeader h)) vs = true
theorem arithmetic {M : Mem} {h : Header} (guard : guardInner4All = true)
    (a : ArithmeticHigh M h) : Arithmetic76 M h := by
  obtain ⟨gl,gp,_,_⟩ := guardInner4All_ok guard
  intro acc ev
  rw [runVF4_eq_replay (twin gl gp _ _)]
  exact a _ ev
end Trial.Entry.Child76.Refine
