import UnifiedFast

namespace Packed674.Unified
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

private theorem drawsE2_eq_drawN : ∀ n, Lvm6.drawsE2 n = Lvm6.drawN n (fun cs => VerifierProgram.ret (cs.map e2OfE))
  | 0 => rfl
  | n + 1 => by
    unfold Lvm6.drawsE2 Lvm6.drawN
    simp only [Bind.bind, Pure.pure, VerifierProgram.sampleChallenge, VerifierProgram.bind]
    congr 1; funext c
    rw [drawsE2_eq_drawN n]
    have hbind : ∀ (m : ℕ) (f : List E → VerifierProgram (List E2)) (g : List E2 → VerifierProgram (List E2)),
        (Lvm6.drawN m f).bind g = Lvm6.drawN m (fun cs => (f cs).bind g) := by
      intro m
      induction m with
      | zero => intro f g; rfl
      | succ m ih => intro f g; unfold Lvm6.drawN; simp only [VerifierProgram.bind]; congr 1; funext x; exact ih _ _
    exact hbind n _ _

private theorem draws4E2_eq_drawsE2 (k : ℕ) : draws4E2 k = Lvm6.drawsE2 (k + 1) := by
  rw [draws4E2_eq_drawN, drawsE2_eq_drawN]

private theorem fDraws_len : ∀ n π tr res, fDraws n π tr = some res → res.1.length = n
  | 0, _, _, _, h => by simp [fDraws, Lvm6.V.VF.pure] at h; rw [← h]; rfl
  | n + 1, π, tr, res, h => by
    simp only [fDraws, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, h2, h3⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h3
    rw [← h3]; simp [fDraws_len n π r1.2 r2 h2]

private theorem twP_draws (n : ℕ) : TwinP (fun v => v.length = n) (List.map FE2.toE2) (Lvm6.drawsE2 n) (fDraws n) :=
  fun π tr => by
    have h := tw_draws n π tr
    cases hf : fDraws n π tr with
    | none =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => exact Option.Rel.none
      | some _ => rw [hr] at h; cases h
    | some r =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        cases h with
        | some hrel => exact Option.Rel.some ⟨⟨hrel.1, fDraws_len n π tr r hf⟩, hrel.2⟩

theorem tw_commit_joint :
    TwinP (fun cs => ∀ c ∈ cs, c.dec.Multiaffine 22) (List.map FClaim.dec) (commit4 194) (commitF) := by
  unfold commit4 commitF
  rw [draws4E2_eq_drawsE2]
  refine tw_bindG (tw_commit 22 194) fun _ => ?_
  refine twP_bind (twP_draws 44) fun zv hzv => ?_
  refine tw_bindG tw_e2Read fun y1 => tw_bindG tw_e2Read fun y2 => ?_
  refine twP_pure ?_ ?_
  · simp only [List.map_cons, List.map_nil, pcF_dec, pcDec, List.map_take, List.map_drop]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [pcF_dec]; exact multiaffine_eqPt22 _ (by simp [hzv]) _
    · rw [pcF_dec]; exact multiaffine_eqPt22 _ (by simp [hzv]) _
private theorem twP_skipRead {α β : Type} {P : β → Prop} {d : β → α} {k : VerifierProgram α} {fk : VF β}
    (hk : TwinP P d k fk) :
    TwinP P d (VerifierProgram.readScalar >>= fun _ => k) (Lvm6.V.VF.bind fRead fun _ => fk) := by
  intro π tr
  cases tr with
  | nil => exact Option.Rel.none
  | cons e rest =>
    cases e with
    | rd o w =>
      simpa [Lvm6.V.VF.bind, fRead, Lvm6.V.replayP, VerifierProgram.readScalar, Bind.bind,
        VerifierProgram.bind, Lvm6.V.NV.val] using hk π rest
    | draw _ | cap _ _ | rows _ _ _ _ _ _ => exact Option.Rel.none

private theorem twP_bindR {α β α' β' : Type} {R : ByteArray → β → α → Prop} {P : β' → Prop} {d' : β' → α'}
    {p : VerifierProgram α} {fp : VF β} {k : α → VerifierProgram α'} {fk : β → VF β'}
    (hp : Twin R p fp) (hk : ∀ π b a, R π b a → ∀ tr,
      Option.Rel (fun r1 r2 => (d' r1.1 = r2.1 ∧ P r1.1) ∧ r2.2 = r1.2.map (Lvm6.V.NV.val π))
        (fk b π tr) (replayP (k a) (tr.map (Lvm6.V.NV.val π)))) :
    TwinP P d' (p >>= k) (Lvm6.V.VF.bind fp fk) := by
  intro π tr
  have h1 := hp π tr
  unfold Lvm6.V.VF.bind
  change Option.Rel _ _ (replayP (VerifierProgram.bind p k) _)
  rw [Lvm6.V.replayP_bind]
  cases hf : fp π tr with
  | none =>
    rw [hf] at h1
    cases hr : replayP p (tr.map (Lvm6.V.NV.val π)) with
    | none => exact Option.Rel.none
    | some _ => rw [hr] at h1; cases h1
  | some r1 =>
    rw [hf] at h1
    cases hr : replayP p (tr.map (Lvm6.V.NV.val π)) with
    | none => rw [hr] at h1; cases h1
    | some r2 =>
      rw [hr] at h1
      cases h1 with
      | some hrel =>
        simp only [Option.bind_some, hrel.2]
        exact hk π r1.1 r2.1 hrel.1 r1.2


theorem tw_batch (sl : List SliceF) (st : List FClaim)
    (hlen : ∀ c ∈ sl, c.pt.length = 22) (hn : sl.length = 2)
    (hst : ∀ c ∈ st, c.dec.Multiaffine 22) :
    TwinP (fun cl => cl.dec.Multiaffine 22) FClaim.dec
      (batch 17 (sl.map SliceF.dec) (st.map FClaim.dec)) (batchFJoint sl st) := by
  unfold batch batchFJoint
  refine tw_bindG tw_sep fun _ => ?_
  refine twP_skipRead ?_
  unfold ringBody
  refine twP_bindR (twin_samples 33) fun π as cs hcs tr => ?_
  subst hcs
  refine tw_guardG _ _ (powHead_iff 17 as)
    (twP_pure (P := fun cl : FClaim => cl.dec.Multiaffine 22) (claimOf6F_dec sl st as) ?_) π tr
  rw [claimOf6F_dec, Lvm6.multiaffine_iff_mle 22]
  refine claimOf6_mle 22 _ _ _ ?_ (by simp [hn]) ?_
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simp [SliceF.dec, hlen d hd]
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact (Lvm6.multiaffine_iff_mle 22 d.dec).mp (hst d hd)

private theorem lane_eq (π : ByteArray) (r : RowsF) (k s : ℕ) :
    lane ((r.dec π).getD k []) s = FE2.toE2 (laneFJoint π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    unfold lane laneFJoint
    simp only
    split_ifs
    · unfold lane4KContig; split_ifs <;> simp
    · unfold lane4KTree96; cases leaf4LaneIdx (s-128) <;> simp
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((Lvm.Replay.bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    unfold lane laneFJoint
    simp only
    split_ifs with hs ht
    · unfold lane4KContig
      rw [ite_eq_left ht, toE2_ofK', toBF64_rowWordF, List.getD_eq_getElem?_getD,
        List.getElem?_drop, List.getD_eq_getElem?_getD, show 96 + (97 - s) = 193 - s by omega]
    · unfold lane4KContig
      rw [ite_eq_right ht, toE2_zero']
    · unfold lane4KTree96
      cases leaf4LaneIdx (s - 128) with
      | none => exact toE2_zero'.symm
      | some idx =>
        simp only [toE2_ofK', toBF64_rowWordF, List.getD_eq_getElem?_getD,
          List.getElem?_take, show 95 - idx < 96 by omega, ite_true]
private theorem lane4E2_eq (π : ByteArray) (r : RowsF) (k s : ℕ) :
    lane4E2 ((r.dec π).getD k []) s = FE2.toE2 (laneF false π r r.os[k]? s) :=
  laneVal_eq false π r k s

private theorem vals4KStd_eq (rs : List RndF) (hi : List FE2)
    (ps : Fin 27 → Fin (2 ^ 22)) (π : ByteArray) (r : RowsF) (k : Fin 27) (p : ℕ) (hp : (ps k : ℕ) = p) :
    vals4KStd lane 22 8 14 (by norm_num)
      (rs.map RndF.dec) (hi.map FE2.toE2) ps (r.dec π) k =
      FE2.toE2 (valAtF 14 8 rs hi p (laneFJoint π r r.os[(k : ℕ)]?)) := by
  unfold vals4KStd valAtF Lvm6.Whir.rowAt
  rw [domE_eq 22 (by norm_num) (ps k) p hp, highEval_eq 14 8 (by norm_num) (by norm_num),
    foldRowE_eq _ 8 rs _ (laneFJoint π r r.os[(k : ℕ)]?) (fun v => lane_eq π r k _),
    Lvm6.V.bitsToNat_zero, toE2_sub']

private theorem fv4KStd_eq (rs : List RndF) (ps : Fin 20 → Fin (2 ^ 20)) (π : ByteArray) (r : RowsF)
    (k : Fin 20) (p : ℕ) (hp : (ps k : ℕ) = p) :
    fv4KStd lane4E2 20 5 (by norm_num) (rs.map RndF.dec) ps (r.dec π) k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0) := by
  unfold fv4KStd Lvm6.Whir.rowAt
  rw [domE_eq 20 (by norm_num) (ps k) p hp,
    foldRowE_eq _ 5 rs _ (laneF false π r r.os[(k : ℕ)]?) (fun v => lane4E2_eq π r k _),
    Lvm6.V.bitsToNat_zero]

private theorem wGlueE2Std_2L_eq (w : WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x))
    (o : TailOut2 E2 13 27 (2 ^ 22))
    (zv : List FE2) (hz1 : o.z = gv ((zv.take 14).map FE2.toE2)) (hz2 : o.z' = gv ((zv.drop 14).map FE2.toE2))
    (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin 27, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (wGlueE2Std_2L 9 5 13 27 22 w o).2 (x.map FE2.toE2) =
      FE2.toE2 (glueF2 φ (zv.take 14) (zv.drop 14) lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * eqL o.z (x.map FE2.toE2) +
    o.lam ^ 2 * eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin 27, o.lam ^ ((k : ℕ) + 3) * colL 14 (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin 27, colL 14 (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF 14 (pk k) (by decide) x]
  have hsum : ∑ k : Fin 27, FE2.toE2 lam ^ ((k : ℕ) + 3) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) =
      FE2.toE2 lam * ∑ k ∈ range 27, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x)) 27,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [hcol, hlam, hsum, ← (toE2_psum lam (fun k => colLF 14 (nwF (kOfNat (pk k))) x) 27).1]
  rw [hφ, hz1, hz2, ← toE2_eqLF 14 (zv.take 14) x, ← toE2_eqLF 14 (zv.drop 14) x,
    glueF2, pow_two, toE2_add', toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_mul']

private theorem finRowsOK4_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOK4 π rs s qv r = true ↔ ∀ k : Fin finLeaf4Std.Fv.t,
      finLeaf4Std.fv (rs.map RndF.dec) (fPos finLeaf4Std.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLeaf4Std.Fv.fpoly (s.map FE2.toE2) lane0).eval
          (finLeaf4Std.Fv.dom (fPos finLeaf4Std.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOK4
  rw [decide_eq_true_iff]
  change (∀ k : Fin 20, _) ↔ ∀ k : Fin 20,
    fv4KStd lane4E2 20 5 (by norm_num) (rs.map RndF.dec)
        (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
      (fpolyE 9 5 (s.map FE2.toE2) lane0).eval
        (domE 20 (by norm_num) (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0) k))
  refine forall_congr' fun k => ?_
  have hp := posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k
  rw [fv4KStd_eq rs _ π r k (posNF 20 6 qv k) hp,
    domE_eq 20 (by norm_num) _ _ hp,
    fpolyEval_eq 9 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

private theorem roundsPT_eq_roundsP (g : ℕ) (hg : g ≤ 64) (n : ℕ) :
    roundsPT chalE2T (2 ^ (64 - g)) n = Lvm6.Whir.roundsP Lvm6.Whir.chalE2 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold roundsPT Lvm6.Whir.roundsP roundPT Lvm6.Whir.roundP
    rw [ih, Lvm6.Whir.chalE2T_toChal,
      show chalE2T.grpT (2 ^ (64 - g)) 1 = Lvm6.Whir.chalE2.grp g 1 from Lvm6.grp6T_two_pow hg 1]

private theorem tw_fin4 (w : WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 9 5 w φ) :
    TwinF id (finPS WtE chalE2T finLeaf4Std.Fv finLeaf4Std.Tf finLeaf4Std.Tq finLeaf4Std.i 5
      finLeaf4Std.fv finLeaf4Std.chk w (FE2.toE2 σ)) (fFin4 φ σ) := by
  unfold finPS fFin4
  have hrds : roundsPT chalE2T finLeaf4Std.Tf 5 = Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5 :=
    roundsPT_eq_roundsP 16 (by decide) 5
  have hgrp : chalE2T.grpT finLeaf4Std.Tq finLeaf4Std.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 :=
    Lvm6.grp6T_two_pow (g := 20) (by decide) 3
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (fPos finLeaf4Std.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 20 6 20 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k)
  rw [hrds, hgrp]
  refine tw_bind (tw_rounds 16 5) fun rs => tw_bind (Lvm6.V.tw_readFs 517) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grp 20 3) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 20 6 20 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOK4 π rs s qv r = true
  · rw [ite_eq_left hok, ite_eq_left ((finRowsOK4_iff π rs s qv r).mp hok)]
    exact tw_sumP 2 (wFolds WtE 5 (rs.map RndF.dec) w).2
      (mleL (msgOf 9 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 9 s) (wFolds_val 5 rs w φ (MA_le 5 9 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 9 s x).symm) 9 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [ite_eq_right hok, ite_eq_right (fun h => hok ((finRowsOK4_iff π rs s qv r).mpr h)), Lvm6.V.replayP_fail]
    exact Option.Rel.none

private theorem padN22_map (x : List FE2) : padN 22 (x.map FE2.toE2) = (padF22 x).map FE2.toE2 :=
  List.ext_getElem (by simp [padN, padF22]) fun i _ _ => by
    simp only [padN, padF22, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

private theorem ood2Split_gv28 (zv : List FE2) (_hzv : zv.length = 28) :
    (ood2Split (initial.L) (gv (zv.map FE2.toE2))).1 = gv ((zv.take 14).map FE2.toE2) ∧
    (ood2Split (initial.L) (gv (zv.map FE2.toE2))).2 = gv ((zv.drop 14).map FE2.toE2) := by
  constructor
  · funext ⟨i, hi⟩
    have hi14 : i < 14 := hi
    simp [ood2Split, gv, Fin.appendEquiv, List.getD_eq_getElem?_getD, hi14]
  · funext ⟨i, hi⟩
    have hi14 : i < 14 := hi
    change (zv.map FE2.toE2).getD (14 + i) 0 = ((zv.drop 14).map FE2.toE2).getD i 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]

private theorem tw_open4_mid (pl : PLv) (cl : FClaim) (hma : cl.dec.Multiaffine 22) :
    TwinF id (lad4PStd (mid4KStd lane
        (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64 pl
        13 8 22 9 5 20 5 27 5 (24137 - 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      finLeaf4Std (w₀4 cl.dec) cl.dec.2) (openingF cl) := by
  have hWok0 : wokE 14 8 (w₀4 cl.dec) := ⟨rfl, MA_w₀4 cl.dec hma⟩
  have hφ0 : ∀ x : List FE2, (w₀4 cl.dec).2 (x.map FE2.toE2) =
      FE2.toE2 (cl.f ((padF22 x).drop 8 ++ (padF22 x).take 8)) := fun x => by
    show FE2.toE2 (cl.f (((padN 22 (x.map FE2.toE2)).drop 8 ++ (padN 22 (x.map FE2.toE2)).take 8).map FE2.ofE2)) = _
    rw [padN22_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold lad4PStd tailP2_4ary mid4KStd openingF
  dsimp only
  rw [show (2 ^ 48 : ℕ) = 2 ^ (64 - 16) by decide,
    show (2 ^ 43 : ℕ) = 2 ^ (64 - 21) by decide,
    roundsPT_eq_roundsP 16 (by decide) 8, draws4E2_eq_drawsE2,
    show chalE2T.grpT (2 ^ (64 - 21)) (tailE2 13 8 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).kq = Lvm6.Whir.chalE2.grp 21 5 from
      Lvm6.grp6T_two_pow (by decide) 5,
    show chalE2T.grpT (2 ^ (64 - 16)) 0 = Lvm6.Whir.chalE2.grp 16 0 from Lvm6.grp6T_two_pow (by decide) 0]
  have hbindAssoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  refine tw_bind (tw_rounds 16 8) fun rs => ?_
  rw [hbindAssoc]; refine tw_bind (Lvm6.V.tw_readFs 8) fun hi => ?_
  rw [hbindAssoc]; refine tw_bind tw_sep fun _ => ?_
  rw [hbindAssoc]; refine tw_bind (tw_commit 20 64) fun _ => ?_
  rw [hbindAssoc]; refine twP_bind (twP_draws 28) fun zv hzv => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y' => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 21 5) fun qv => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 16 0) fun lv => ?_
  set L0 := tailE2 13 8 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hps : (List.ofFn fun k => (qPos L0 (qv.map FE2.toE2) k : ℕ)) = posListF 22 5 27 qv :=
    congrArg List.ofFn (funext fun k => posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k)
  rw [hps, hbindAssoc]
  refine tw_bindR (twin_query 0 (posListF 22 5 27 qv)) fun π r rows hr tr => ?_
  subst hr
  dsimp only [Bind.bind, VerifierProgram.bind]
  set lam := lv.getD 0 0
  set o : TailOut2 E2 13 27 (2 ^ 22) :=
    ⟨hi.map FE2.toE2, (ood2Split L0 (gv (zv.map FE2.toE2))).1,
      (ood2Split L0 (gv (zv.map FE2.toE2))).2, FE2.toE2 y, FE2.toE2 y',
      qPos L0 (qv.map FE2.toE2), (lv.map FE2.toE2).getD 0 0,
      ∑ k : Fin 27, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
        vals4KStd lane 22 8 14 (by norm_num)
          (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k⟩
  have hlam : o.lam = FE2.toE2 lam := (toE2_getD lv 0).symm
  obtain ⟨hz1, hz2⟩ := ood2Split_gv28 zv hzv
  have hcSum : o.cSum = FE2.toE2 (lam * (psum lam (fun k => valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[k]?)) 27).1) := by
    show ∑ k : Fin 27, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) * _ = _
    have hterm : ∀ k : Fin 27,
        ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
          vals4KStd lane 22 8 14 (by norm_num)
            (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k =
        FE2.toE2 lam * (FE2.toE2 lam ^ ((k : ℕ) + 2) *
          FE2.toE2 (valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[(k : ℕ)]?))) := fun k => by
      have hv := vals4KStd_eq rs hi (qPos L0 (qv.map FE2.toE2)) π r k
        (posNF 22 5 qv k) (posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k)
      calc _ = FE2.toE2 lam ^ ((k : ℕ) + 3) *
            FE2.toE2 (valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[(k : ℕ)]?)) :=
            congrArg₂ (· * ·) (congrArg (· ^ ((k : ℕ) + 3)) (toE2_getD lv 0).symm) hv
        _ = _ := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) *
      FE2.toE2 (valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[k]?))) 27,
      toE2_mul', (toE2_psum lam _ 27).1]
  have hσEq : gluedCSum (foldsC 8 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum =
      FE2.toE2 (foldsCF 8 rs cl.v + lam * y + lam * lam * y' +
        lam * (psum lam (fun k => valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[k]?)) 27).1) := by
    unfold gluedCSum
    rw [show cl.dec.2 = FE2.toE2 cl.v from rfl, foldsC_eq 8 rs cl.v, hlam, hcSum, pow_two]
    simp only [toE2_add', toE2_mul']; rfl
  have hwr1 : WR 9 5 (wGlueE2Std_2L 9 5 13 27 22 (wFolds WtE 8 (rs.map RndF.dec) (w₀4 cl.dec)) o)
      (glueF2 (fun z => cl.f ((padF22 (alphasF 8 rs ++ z)).drop 8 ++ (padF22 (alphasF 8 rs ++ z)).take 8))
        (zv.take 14) (zv.drop 14) lam (posNF 22 5 qv)) := by
    refine ⟨hglue_E2Std_2L (by norm_num) (w₀4 cl.dec) hWok0 _ o, fun x => ?_⟩
    exact wGlueE2Std_2L_eq _ (fun z => cl.f ((padF22 (alphasF 8 rs ++ z)).drop 8 ++ (padF22 (alphasF 8 rs ++ z)).take 8))
      (fun z => wFolds_val 8 rs (w₀4 cl.dec) _ (MA_le 8 14 (w₀4 cl.dec).2 hWok0.2) hφ0 z)
      o zv hz1 hz2 lam hlam (posNF 22 5 qv) (fun k => posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k) x
  change Option.Rel _ _ (replayP (finPS WtE chalE2T finLeaf4Std.Fv finLeaf4Std.Tf finLeaf4Std.Tq finLeaf4Std.i 5
    finLeaf4Std.fv finLeaf4Std.chk (wGlueE2Std_2L 9 5 13 27 22 (wFolds WtE 8 (rs.map RndF.dec) (w₀4 cl.dec)) o)
    (gluedCSum (foldsC 8 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum)) _)
  rw [hσEq]
  exact tw_fin4 _ _ _ hwr1 π tr

theorem twin (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x y : Hdr4) :
    Twin4 Eq (program x y) (ofVF (programF x y)) := by
  refine twin4_of_twinF ?_
  unfold program reductions programF finish
  refine twP_bind tw_commit_joint fun c0 hc0 => ?_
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
  exact tw_open4_mid params.levels cl hcl

end Packed674.Unified
