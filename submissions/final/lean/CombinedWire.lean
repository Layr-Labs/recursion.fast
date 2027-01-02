-- Deployed compact Shape-B verifier `VSBcompact` (`M = 22`, `25x24x24-TIGHT-b224`, bipartite 224-bit `VBip`):
-- guard-off rejection (`VSBcompact_off`), query cap (`queries_VSBcompact`), scheme congruence
-- (`combined_schemeBU_eq`), and replay refinement (`VSBcompact_replays`).
import CombinedEnd
import FourCheckpointEvaluator
import CompactBCert

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset

def endWord (w : BoundaryWord) : EndF :=
  ⟨w.point,w.weights.forward,w.weights.backward,w.weights.direct,w.value⟩

def projected (c : FClaim) : FClaim := ⟨pushedWeight c.f,c.v⟩

theorem projectedDec (c : FClaim) : (projected c).dec = pushedClaim c.dec := by
  refine Prod.ext (funext fun x => ?_) rfl
  change (pushedWeight c.f (x.map FE2.ofE2)).toE2 = pushedWeight c.dec.1 x
  have restrict (j : ℕ) :
      (x.map FE2.ofE2).take 8 ++ bitsF j 14 = ((x.take 8) ++ bitsF j 14).map FE2.ofE2 := by
    rw [List.map_append,List.map_take]
    congr 1
    have h := congrArg (List.map FE2.ofE2) (decBits j 14)
    simpa [List.map_map,Function.comp_def] using h
  have blk (i j : ℕ) : (blockWeight c.f i j (x.map FE2.ofE2)).toE2 = blockWeight c.dec.1 i j x := by
    simp only [blockWeight,restrict,toE2_mul',toE2_eqAtF,List.map_drop,map_toE2_ofE2]
    rfl
  have sumDec (f : ℕ → FE2) : (∑ j ∈ range 34, f j).toE2 = ∑ j ∈ range 34, (f j).toE2 := map_sum tE f _
  simp only [pushedWeight,toE2_add',sumDec,blk]
  rfl

def residues (p : FrontWord) : List FClaim :=
  [projected (cLinkDF p.1.2),Six.Fast.fastLeaf p.1.1.2.2,projected (Six.Fast.fastRegion base6.Ti p.2)]

theorem residuesDec (hg : guard6 = true) (hc : regChkB base6.Ti = true) (x : Hdr) (p : FrontWord) :
    (residues p).map FClaim.dec = afterFrob base6.Ti (frontDec p) := by
  simp only [residues,List.map_cons,List.map_nil,afterFrob,projectedDec,cLinkDF_dec,Six.Fast.fastLeaf_dec,
    Six.Fast.fastRegion_dec base6.Ti (instOkB_dep_fast hg x).str hc p.2]
  rfl

def switch (sp : EndF) (w : BitClaimF) : VF FClaim :=
  VF.bind (fE2Sample gC1) fun mu => VF.bind (fFrobRounds 6) fun rl => VF.pure (mergedClaim sp w mu rl)

theorem switchTwin (sp : EndF) (w : BitClaimF) :
    TwinF FClaim.dec (frobEndBFour sp.dec w.dec) (switch sp w) := by
  unfold frobEndBFour switch
  exact tw_bind (tw_e2Sample gC1) fun mu => twP_bind (tw_frobRounds 6) fun rl hl =>
    tw_pure (mergedClaim_dec sp w mu rl hl)

def fastPhase (x : Hdr) (y : FE2) : VF (FClaim × List FClaim) :=
  VF.bind (frontF x y) fun p =>
  VF.bind (switch (endWord p.1.1.1) (wBitOfFB p.2)) fun c => VF.pure (c,residues p)

def phaseDec (o : FClaim × List FClaim) : PhaseOutput := (o.1.dec,o.2.map FClaim.dec)

theorem phaseTwin (hg : guard6 = true) (hc : regChkB base6.Ti = true) (x : Hdr) (y : FE2) :
    TwinF phaseDec (openingPhase base6.Ti x y.toE2) (fastPhase x y) := by
  unfold openingPhase fastPhase
  refine tw_bind (frontTwin hg x y) fun p => ?_
  have h := switchTwin (endWord p.1.1.1) (wBitOfFB p.2)
  have hw : (wBitOfFB p.2).dec = PhB.wBitOf (outBD p.2) := by rw [wBitOfFB_eq, wBitOfF_dec]
  rw [hw] at h
  exact tw_bind h fun c => tw_pure (Prod.ext rfl (residuesDec hg hc x p))

def simpleRest (x : Hdr) (y : FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind (fastPhase x y) fun o =>
  VF.bind (fRingPhaseB P17B o.1 (c0 :: c1 :: o.2)) fun cl => fWhirPB cl.f cl.v

def simpleProgram (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c => simpleRest x y c.1 c.2

theorem programTwin (hg : guard6 = true) (hc : regChkB base6.Ti = true) (xs : List UInt8) :
    TwinF id (prog base6.Ti xs) (simpleProgram (hdrView P17B xs)) := by
  unfold prog simpleProgram
  refine tw_bind tw_e2Read fun y => tw_bindRA tw_commitB commitB_ma fun c hpair => ?_
  unfold rest simpleRest
  refine tw_bindRA (phaseTwin hg hc _ _) (phaseMA _ _ _) fun o ho => ?_
  have hr := tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
  simp only [List.map_cons] at hr
  exact tw_bindRA hr (ringPhaseB_ma P17B _ _ ho.1 (batch_ma ho hpair.1 hpair.2)) fun cl hcl =>
    tw_whirPB cl hcl

noncomputable def decisionSpec (π : ByteArray) (acc : List NV) : Bool :=
  V.replay (prog base6.Ti ((bl π).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val π)).reverse

theorem decisionOfProgram {program : Hdr → VF Bool} (h : ∀ x, program x = simpleProgram x)
    (hg : guard6 = true) (hc : regChkB base6.Ti = true) (π : ByteArray) (acc : List NV) :
    (match program (hdrView P17B (hdrBytesB π)) π acc.reverse with
      | some (b, []) => b | _ => false) = decisionSpec π acc := by
  unfold decisionSpec
  rw [h,replay_eq,← List.map_reverse,← hdrBytesB_eq]
  have ht := programTwin hg hc (hdrBytesB π) π acc.reverse
  revert ht
  generalize simpleProgram (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (prog base6.Ti (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro ht
  cases ht with
  | none => rfl
  | some ht =>
    obtain ⟨hb,hr⟩ := ht
    rename_i b a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨a1,a2⟩ := a
    simp only [id] at hb hr
    subst hb hr
    cases b2 <;> rfl

open LeanVM.Parameters Lvm Lvm.E2V Lvm6.V Lvm6.VBMulti Lvm6.Subfield32.Fast Finset

def blockScale (hi : List FE2) (s : Array FE2) (dst : ℕ) :=
  m2B (eqAtFB hi (dst/256)) (s.getD (dst%256) 0)

theorem blockDot (W : List FE2 → FE2) (src dst : ℕ) (lo hi s : List FE2) (hl : lo.length=8) :
    dot8 (blockWeight W src dst) lo hi s =
      W (lo ++ bitsF src 14) * blockScale hi s.toArray dst := by
  let k := dst % 256
  have hk : k < 256 := Nat.mod_lt _ (by decide)
  have he (j : ℕ) (hj : j < 256) :
      blockWeight W src dst (lo ++ cubePtF 8 j ++ hi) =
      if k = j then W (lo ++ bitsF src 14) * eqAtF hi (dst/256) else 0 := by
    unfold blockWeight
    rw [List.append_assoc,← hl,List.take_left,List.drop_left,eqAtF_append,cubePtF_length,hl,
      eqAtF_mod (cubePtF 8 j),cubePtF_length,cubePtF_eq_bitsF]
    change _ * (eqAtF (bitsF j 8 : List FE2) k * _) = _
    rw [eqAtF_bitsF_lt (m:=8) (F:=FE2) hj hk]
    by_cases h : k=j <;> simp [h]
  unfold dot8
  rw [sumR_eq_sum',sum_congr rfl (fun j hj => congrArg (· * s.getD j 0) (he j (mem_range.mp hj)))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,hk,ite_true,blockScale,m2B_mul,
    eqAtFB_eq,List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,k,mul_assoc]

def projectionDelta (get : ℕ → FE2) (hi : List FE2) (s : Array FE2) : FE2 :=
  let u := blockScale hi s
  (sumRangeFE2 34 fun j => m2B (get (xBlock j)) (u (checkpointBlock j) + u (xBlock j))) +
  (sumRangeFE2 34 fun j => m2B (get (resultBlock j)) (u (xBlock j) + u (resultBlock j)))

theorem projectionDot (W : List FE2 → FE2) (lo hi s : List FE2) (hl : lo.length=8) :
    dot8 (pushedWeight W) lo hi s = dot8 W lo hi s +
      projectionDelta (fun i => W (lo ++ bitsF i 14)) hi s.toArray := by
  unfold pushedWeight
  simp only [dot8_add,dot8_finsum,blockDot W _ _ lo hi s hl,
    projectionDelta,sumRangeFE2_eq,m2B_mul,mul_add,add_assoc]

def sparsePoly (f : ℕ → FE2) : List FE2 :=
  (List.range 256).map fun z => if z%4=0 ∧ z<136 then f (z/4) else 0

private theorem sparseAt (f : ℕ → FE2) {z : ℕ} (hz : z<256) :
    (sparsePoly f).getD z 0 = ∑ j ∈ range 34, if z=4*j then f j else 0 := by
  simp only [sparsePoly,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hz,
    Option.map_some,Option.getD_some]
  split_ifs with h
  · rw [sum_eq_single (z/4)]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  · symm
    exact sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)

private theorem bitsJoin (a b hi lo : ℕ) (hl : lo < 2^a) :
    (bitsF (2^a*hi+lo) (a+b) : List FE2) = bitsF lo a ++ bitsF hi b := by
  induction a generalizing lo with
  | zero =>
    have : lo=0 := by omega
    subst lo
    simp [bitsF]
  | succ a ih =>
    simp only [Nat.succ_add,bitsF,List.cons_append]
    have hp : 2^(a+1)=2*2^a := by rw [pow_succ,mul_comm]
    have hm : (2^(a+1)*hi+lo)%2=lo%2 := by rw [hp,mul_assoc]; omega
    have hd : (2^(a+1)*hi+lo)/2=2^a*hi+lo/2 := by rw [hp,mul_assoc]; omega
    rw [hm,hd,ih (lo/2) (by rw [hp] at hl; omega)]

theorem sparseDot (W : List FE2 → FE2) (lo : List FE2) (h : ℕ) (f : ℕ → FE2) :
    dot8 W lo (bitsF h 6) (sparsePoly f) = ∑ j ∈ range 34, W (lo ++ bitsF (h*256+4*j) 14) * f j := by
  unfold dot8
  rw [sumR_eq_sum']
  trans ∑ i ∈ range 256, ∑ j ∈ range 34,
    if i=4*j then W ((lo ++ cubePtF 8 i) ++ bitsF h 6) * f j else 0
  · refine sum_congr rfl fun i hi => ?_
    rw [sparseAt f (mem_range.mp hi),mul_sum]
    simp only [mul_ite,mul_zero]
  · rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [sum_ite_eq',if_pos (mem_range.mpr (by omega)),List.append_assoc,cubePtF_eq_bitsF,
      ← bitsJoin 8 6 h (4*j) (by omega)]
    rw [show 2^8*h+4*j=h*256+4*j by omega]
def correctionPoly (result : Bool) (hi : List FE2) (s : Array FE2) : List FE2 :=
  let u := blockScale hi s
  sparsePoly fun j => if result then u (xBlock j) + u (resultBlock j)
    else u (checkpointBlock j) + u (xBlock j)

theorem corrections (W : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 W lo (bitsF 29 6) (correctionPoly false hi s.toArray) +
    dot8 W lo (bitsF 37 6) (correctionPoly true hi s.toArray) =
    projectionDelta (fun i => W (lo ++ bitsF i 14)) hi s.toArray := by
  simp only [correctionPoly,sparseDot,projectionDelta,xBlock,resultBlock,sumRangeFE2_eq,m2B_mul,
    Bool.false_eq_true,ite_false,ite_true]

def linkTerm (kc lo hi : List FE2) (p : List FE2) (a : Array FE2) : FE2 :=
  let b := pushSA a
  cLinkDot8D kc lo hi (eqKernelAFB hi) p b.toList a b

def regionTerm (o : OutBF) (lo hi : List FE2) (p : List FE2) (a : Array FE2) : FE2 :=
  Six.Fast.regionDot o lo hi (eqKernelAFB hi) p a

def corrected (eval : List FE2 → List FE2 → Array FE2 → FE2)
    (hi s : List FE2) (sa : Array FE2) : FE2 :=
  let a := correctionPoly false hi sa
  let b := correctionPoly true hi sa
  eval hi s sa + (eval (bitsF 29 6) a a.toArray + eval (bitsF 37 6) b b.toArray)

theorem corrected_eq (W : List FE2 → FE2) (lo hi s : List FE2) (hl : lo.length=8) (hh : hi.length=6)
    (eval : List FE2 → List FE2 → Array FE2 → FE2)
    (he : ∀ h p, h.length=6 → eval h p p.toArray = dot8 W lo h p) :
    corrected eval hi s s.toArray = dot8 (pushedWeight W) lo hi s := by
  unfold corrected
  dsimp only
  rw [he _ _ hh,he _ _ (bitsF_length ..),he _ _ (bitsF_length ..),corrections,projectionDot _ _ _ _ hl]

theorem correctedLink (kc lo hi s : List FE2) (hl : lo.length=8) (hh : hi.length=6) :
    corrected (linkTerm kc lo) hi s s.toArray = dot8 (projected (cLinkDF kc)).f lo hi s := by
  rw [← cLinkDFB_eq]
  exact corrected_eq _ _ _ _ hl hh _ (fun h p hp => cLinkDot8D_eq kc lo h _ p hl hp rfl)


open Lvm6.SPB Lvm.Typed

def headerLaneWeight (ry lo : List FE2) : FE2 :=
  ∑ l ∈ Ico 15 101, m2B (eqAtFB ry (QD.pubBase base6.Ti + l)) (eqAtFB lo (128+l))

def headerAt (val : FE2) (t : ℕ) (hi : List FE2) (a : Array FE2) : FE2 :=
  m2B val (m2B (eqAtFB hi (streamSlotB t)) (a.getD 202 0))

private theorem headerAt_eq (t : ℕ) (ry lo hi : List FE2) (a : Array FE2) (hl : lo.length = 8) :
    headerAt (headerLaneWeight ry lo) t hi a = Six.Fast.lanesDot t ry lo hi a := by
  simp only [headerAt,headerLaneWeight,Six.Fast.lanesDot,Six.Fast.cellDot,m2B_mul,eqAtFB_eq,sum_mul]
  refine sum_congr rfl fun l h => ?_
  have hlt := (mem_Ico.mp h).2
  have ha : accCell t l = 51840+l+65536*streamSlotB t := rfl
  have loEq : eqAtF lo (accCell t l) = eqAtF lo (128+l) := by
    rw [eqAtF_mod lo (accCell t l),hl,ha]
    change eqAtF lo ((51840+l+65536*streamSlotB t)%256) = _
    rw [show (51840+l+65536*streamSlotB t)%256=128+l by omega]
  rw [loEq,ha,show (51840+l+65536*streamSlotB t)/65536 = streamSlotB t by omega,
    show (51840+l+65536*streamSlotB t)/256%256 = 202 by omega]
  ring

/-- An aligned short piece has one high address throughout its interval. -/
def livePiece (t : ℕ) (ry lo hi : List FE2) (hiTab pre : Array FE2) (lad : Array (Array FE2))
    (tabs : RegTabs) (s : List FE2) (a : Array FE2) (e : YSrc × YReg × ℕ) : FE2 :=
  let n := e.2.1.log
  let q := e.2.2 / 65536
  if n ≤ 16 ∧ n ≤ ry.length ∧ e.2.1.base % 2^n = 0 ∧ e.2.2 % 2^n = 0 ∧
      q < 64 ∧ hiTab.getD q 0 = 0 then 0
  else pieceDot8 t ry lo hi hiTab pre lad tabs s a e

private theorem livePiece_eq (t : ℕ) (ry lo hi : List FE2) (hiTab pre : Array FE2) (lad : Array (Array FE2))
    (tabs : RegTabs) (s : List FE2) (a : Array FE2) (e : YSrc × YReg × ℕ) :
    livePiece t ry lo hi hiTab pre lad tabs s a e = pieceDot8 t ry lo hi hiTab pre lad tabs s a e := by
  unfold livePiece
  dsimp only
  split
  · rename_i h
    obtain ⟨hn,hr,hb,hw,hq,hz⟩ := h
    have h22 : e.2.1.log≤22 := by omega
    by_cases h8 : e.2.1.log≤8 <;> simp [pieceDot8,hr,hn,h22,hb,hw,h8,hq,hz,m2B_mul]
  · rfl

def regionWith (o : OutBF) (lo : List FE2) (pre : Array FE2) (tabs : RegTabs)
    (lane : FE2) (hi s : List FE2) (a : Array FE2) : FE2 :=
  let tx := [o.ry2.getD yVars 0]
  let ry := o.ry2.take yVars
  let hiTab := eqKernelAFB hi
  let lad := (foldLadderGo ((ry.drop 8).take 8) 128 a).toArray
  let row := fun t => livePiece t ry lo hi hiTab pre lad tabs s a
  let s0 := baseAllPiecesB0.foldl (fun acc e => acc + row 0 e) 0
  let s1 := baseAllPiecesB1.foldl (fun acc e => acc + row 1 e) 0
  let x0 := eqAtFB tx 0
  let x1 := eqAtFB tx 1
  (m2B x0 s0 + m2B x1 s1) + m2B x0 (headerAt lane 0 hi a) + m2B x1 (headerAt lane 1 hi a)

/-- The part of `livePiece`'s skip test that depends on the piece alone (size, alignment, high address). -/
def pieceSkipStatic (e : YSrc × YReg × ℕ) : Bool :=
  decide (e.2.1.log ≤ 16 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 ∧ e.2.2 / 65536 < 64)

/-- Each piece with its static skip flag and its high address, built once (top-level constants below). -/
def piecesS (ps : List (YSrc × YReg × ℕ)) : Array ((YSrc × YReg × ℕ) × Bool × ℕ) :=
  (ps.map fun e => (e, pieceSkipStatic e, e.2.2 / 65536)).toArray

def baseAllPiecesB0S : Array ((YSrc × YReg × ℕ) × Bool × ℕ) := piecesS baseAllPiecesB0
def baseAllPiecesB1S : Array ((YSrc × YReg × ℕ) × Bool × ℕ) := piecesS baseAllPiecesB1

/-- `livePiece` with the static test precomputed and `ry.length` passed in. -/
@[inline] def livePieceS (t : ℕ) (ry lo hi : List FE2) (ryLen : ℕ) (hiTab pre : Array FE2) (lad : Array (Array FE2))
    (tabs : RegTabs) (s : List FE2) (a : Array FE2) (x : (YSrc × YReg × ℕ) × Bool × ℕ) : FE2 :=
  if x.2.1 = true ∧ x.1.2.1.log ≤ ryLen ∧ hiTab.getD x.2.2 0 = 0 then 0
  else pieceDot8 t ry lo hi hiTab pre lad tabs s a x.1

private theorem livePieceS_eq (t : ℕ) (ry lo hi : List FE2) (hiTab pre : Array FE2) (lad : Array (Array FE2))
    (tabs : RegTabs) (s : List FE2) (a : Array FE2) (e : YSrc × YReg × ℕ) :
    livePieceS t ry lo hi ry.length hiTab pre lad tabs s a (e, pieceSkipStatic e, e.2.2 / 65536) =
      livePiece t ry lo hi hiTab pre lad tabs s a e := by
  unfold livePieceS livePiece pieceSkipStatic
  dsimp only
  by_cases h : e.2.1.log ≤ 16 ∧ e.2.1.log ≤ ry.length ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧
      e.2.2 % 2 ^ e.2.1.log = 0 ∧ e.2.2 / 65536 < 64 ∧ hiTab.getD (e.2.2 / 65536) 0 = 0
  · rw [if_pos h, if_pos ⟨by simp [h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1], h.2.1, h.2.2.2.2.2⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    simp only [decide_eq_true_eq] at h1
    exact h ⟨h1.1, h2, h1.2.1, h1.2.2.1, h1.2.2.2, h3⟩

private theorem foldl_piecesS (ps : List (YSrc × YReg × ℕ)) (f : (YSrc × YReg × ℕ) × Bool × ℕ → FE2)
    (g : YSrc × YReg × ℕ → FE2) (hfg : ∀ e, f (e, pieceSkipStatic e, e.2.2 / 65536) = g e) :
    (piecesS ps).foldl (fun acc x => acc + f x) 0 = ps.foldl (fun acc e => acc + g e) 0 := by
  unfold piecesS
  rw [List.foldl_toArray', List.foldl_map]
  · simp only [hfg]
  · rfl

/-- `regionWith` over the precomputed piece arrays (`regionWithS_eq`). -/
def regionWithS (o : OutBF) (lo : List FE2) (pre : Array FE2) (tabs : RegTabs)
    (lane : FE2) (hi s : List FE2) (a : Array FE2) : FE2 :=
  let tx := [o.ry2.getD yVars 0]
  let ry := o.ry2.take yVars
  let ryLen := ry.length
  let hiTab := eqKernelAFB hi
  let lad := (foldLadderGo ((ry.drop 8).take 8) 128 a).toArray
  let row := fun t => livePieceS t ry lo hi ryLen hiTab pre lad tabs s a
  let s0 := baseAllPiecesB0S.foldl (fun acc x => acc + row 0 x) 0
  let s1 := baseAllPiecesB1S.foldl (fun acc x => acc + row 1 x) 0
  let x0 := eqAtFB tx 0
  let x1 := eqAtFB tx 1
  (m2B x0 s0 + m2B x1 s1) + m2B x0 (headerAt lane 0 hi a) + m2B x1 (headerAt lane 1 hi a)

private theorem regionWithS_eq (o : OutBF) (lo : List FE2) (pre : Array FE2) (tabs : RegTabs)
    (lane : FE2) (hi s : List FE2) (a : Array FE2) :
    regionWithS o lo pre tabs lane hi s a = regionWith o lo pre tabs lane hi s a := by
  unfold regionWithS regionWith baseAllPiecesB0S baseAllPiecesB1S
  dsimp only
  rw [foldl_piecesS _ _ _ (livePieceS_eq 0 _ _ _ _ _ _ _ _ _), foldl_piecesS _ _ _ (livePieceS_eq 1 _ _ _ _ _ _ _ _ _)]

private theorem regionWithS_fun (o : OutBF) (lo : List FE2) (pre : Array FE2) (tabs : RegTabs) (lane : FE2) :
    regionWithS o lo pre tabs lane = regionWith o lo pre tabs lane :=
  funext fun hi => funext fun s => funext fun a => regionWithS_eq o lo pre tabs lane hi s a

def sharedRegion (o : OutBF) (lo hi s : List FE2) (a : Array FE2) : FE2 :=
  let ry := o.ry2.take yVars
  let pre := (eqPreGo ry lo 1).toArray
  let tabs := regTabsOf ry lo
  let lane := headerLaneWeight ry lo
  corrected (regionWithS o lo pre tabs lane) hi s a

private theorem sharedRegion_eq (o : OutBF) (lo hi s : List FE2) (a : Array FE2) (hl : lo.length=8) :
    sharedRegion o lo hi s a = corrected (regionTerm o lo) hi s a := by
  have h (hh p : List FE2) (v : Array FE2) :
      regionWith o lo (eqPreGo (o.ry2.take yVars) lo 1).toArray (regTabsOf (o.ry2.take yVars) lo)
        (headerLaneWeight (o.ry2.take yVars) lo) hh p v = regionTerm o lo hh p v := by
    simp only [regionWith,regionTerm,Six.Fast.regionDot,regTotalDot8, livePiece_eq, headerAt_eq _ _ _ _ _ hl]
  unfold sharedRegion
  dsimp only
  rw [regionWithS_fun]
  rw [funext fun hh => funext fun p => funext (h hh p)]

theorem correctedRegion (o : OutBF) (lo hi s : List FE2) (hl : lo.length=8) (hh : hi.length=6) :
    corrected (regionTerm o lo) hi s s.toArray = dot8 (projected (Six.Fast.fastRegion base6.Ti o)).f lo hi s :=
  corrected_eq _ _ _ _ hl hh _ (fun h p hp => Six.Fast.regionDot_eq o lo h p hl hp)


open Lvm.Typed Lvm.Loop Lvm.M3
abbrev PointValue := List FE2 × FE2

def terminal (c0 c1 : PointValue) (p : FrontWord) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2) :
    VF Bool :=
  let sp := endWord p.1.1.1
  let w := wBitOfFB p.2
  let a := p.1.1.2.2
  let cs := Six.Fast.accCoefficients a
  let eqs := eqArrB 7 a.zs
  let coeffs := powersF gamma 6
  let value := dotF coeffs [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.value + mu * w.v),
    0,Six.Fast.leafValue a cs eqs,sumF p.2.rv]
  fWhirPBD (fun lo hi s sA =>
    let d0 := pcDot8Safe c0.1 lo hi s sA
    let d1 := pcDot8Safe c1.1 lo hi s sA
    let dF := if sp.point.length=16 then mergedDot sp w mu rl lo hi s sA
              else dot8 (mergedClaim sp w mu rl).f lo hi s
    let dL := corrected (linkTerm p.1.2 lo) hi s sA
    let dA := Six.Fast.leafDotTab cs eqs lo hi sA
    let dR := sharedRegion p.2 lo hi s sA
    dotF coeffs [d0,d1,dF,dL,dA,dR]) value

private theorem batchDot (gamma : FE2) (cs : List FClaim) (lo hi s : List FE2) :
    dot8 (batchF gamma cs).f lo hi s =
      dotF (powersF gamma cs.length) (cs.map fun c => dot8 c.f lo hi s) := by
  have hz : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF gamma cs.length) cs 0 (fun _ => 0) hz

theorem terminal_eq (c0 c1 : PointValue) (p : FrontWord) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2) :
    terminal c0 c1 p mu rl gamma =
      let f := mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl
      let c := batchF gamma (pcFB c0 :: pcFB c1 :: f :: residues p)
      fWhirPB c.f c.v := by
  dsimp only
  unfold terminal
  simp only [Six.Fast.leafValue_eq]
  rw [← fWhirPBB_eq]
  refine fWhirPBD_eq _ _ _ fun lo hi s hl hh => ?_
  rw [batchDot]
  change dotF (powersF gamma 6) _ = dotF (powersF gamma 6) _
  apply congrArg (dotF (powersF gamma 6))
  simp only [residues,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨pcDot8Safe_eq _ _ _ _ hl hh,pcDot8Safe_eq _ _ _ _ hl hh,?_,?_,?_,?_⟩
  · split
    · exact mergedDot_eq _ _ _ _ _ _ _ (by assumption) hl hh
    · rfl
  · exact correctedLink _ _ _ _ hl hh
  · rw [Six.Fast.leafDotTab_eq,Six.Fast.leafDot_eq _ _ _ _ hl]
  · rw [sharedRegion_eq _ _ _ _ _ hl, correctedRegion _ _ _ _ hl hh]

def directProgram (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (frontF x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => terminal c.1 c.2 p mu rl (v.getD 0 0)

theorem direct_eq (x : Hdr) : directProgram x = simpleProgram x := by
  unfold directProgram simpleProgram
  rw [← fCommitBB_eq]
  unfold fCommitBD fCommitBB simpleRest fastPhase switch fRingPhaseB claimOfBHF
  simp only [vf_bind_assoc,vf_bind_pure_left,vf_bind_guard_left]
  refine vf_bind_congr _ fun y => vf_bind_congr _ fun _ => vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z => vf_bind_congr _ fun y0 => vf_bind_congr _ fun y1 =>
    vf_bind_congr _ fun p => vf_bind_congr _ fun mu => vf_bind_congr _ fun rl =>
    vf_guard_congr _ (vf_bind_congr _ fun v => ?_)
  exact terminal_eq _ _ _ _ _ _

def decision (π : ByteArray) (acc : List NV) : Bool :=
  match directProgram (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b,[]) => b
  | _ => false

theorem decision_eq (hg : guard6 = true) (hc : regChkB base6.Ti = true) :
    decision = decisionSpec := funext fun π => funext fun acc => decisionOfProgram direct_eq hg hc π acc

end Lvm6.KBB.Four.Fast

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (KBB.Four.Fast.decision) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`expandFront` fixes header word `b = 1` unconditionally). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-! ## 1. Guard-off rejection & query cap -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw W.VSoff
  simp [hfl]

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (KBB.Four.Fast.decision) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## 2. Direct `Lvm.Bip.VBip` congruence & replay theorem -/

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π := rfl
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 824 := Lvm6.Cert.hdr6_some e
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S := (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl

/-- **Main replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has an admissible compact size `SizeBC π.size` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.Bip.VBip (schemeBU ...) (fun _ => .mchg)` on `L`. -/
theorem VSBcompact_replays (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    SizeBC π.size ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L = some true := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L
            (KBB.Four.Fast.decision) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨(isSizeBC_iff _).mp hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq := KBB.Four.Fast.decision_eq hf'.1 hf'.2
          have hspec : (Lvm.Bip.VS6MBip Cert.magicB (toVB P17B)
              KBB.Four.Fast.decisionSpec vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (Lvm6.Subfield32.Snd.P₂ x) acc.reverse)
            KBB.Four.Fast.decisionSpec (fun _ _ => rfl)] at hspec
          rw [combined_schemeBU_eq Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CombinedWire

/-! ## The terminal dot as a definition (CN-VS packaging addition; no existing declaration changes) -/

namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.SPB Lvm.Typed Lvm.Loop Lvm.M3

/-- **The leader's terminal dot** `D lo hi s sA`: the opening argument of `terminal`, which computes the batched
claim's `dot8` (`terminalDot_eq`). -/
def terminalDot (c0 c1 : PointValue) (p : FrontWord) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2)
    (lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  let sp := endWord p.1.1.1
  let w := wBitOfFB p.2
  let a := p.1.1.2.2
  let cs := Six.Fast.accCoefficients a
  let eqs := eqArrB 7 a.zs
  let coeffs := powersF gamma 6
  let d0 := pcDot8Safe c0.1 lo hi s sA
  let d1 := pcDot8Safe c1.1 lo hi s sA
  let dF := if sp.point.length=16 then mergedDot sp w mu rl lo hi s sA
            else dot8 (mergedClaim sp w mu rl).f lo hi s
  let dL := corrected (linkTerm p.1.2 lo) hi s sA
  let dA := Six.Fast.leafDotTab cs eqs lo hi sA
  let dR := sharedRegion p.2 lo hi s sA
  dotF coeffs [d0,d1,dF,dL,dA,dR]

/-- **`terminalDot` is the batched claim's `dot8`** (the inner step of `terminal_eq`). -/
theorem terminalDot_eq (c0 c1 : PointValue) (p : FrontWord) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2)
    (lo hi s : List FE2) (hl : lo.length = 8) (hh : hi.length = 6) :
    terminalDot c0 c1 p mu rl gamma lo hi s s.toArray =
      dot8 (batchF gamma (pcFB c0 :: pcFB c1 :: mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl ::
        residues p)).f lo hi s := by
  unfold terminalDot
  dsimp only
  rw [batchDot]
  change dotF (powersF gamma 6) _ = dotF (powersF gamma 6) _
  apply congrArg (dotF (powersF gamma 6))
  simp only [residues,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨pcDot8Safe_eq _ _ _ _ hl hh,pcDot8Safe_eq _ _ _ _ hl hh,?_,?_,?_,?_⟩
  · split
    · exact mergedDot_eq _ _ _ _ _ _ _ (by assumption) hl hh
    · rfl
  · exact correctedLink _ _ _ _ hl hh
  · rw [Six.Fast.leafDotTab_eq,Six.Fast.leafDot_eq _ _ _ _ hl]
  · rw [sharedRegion_eq _ _ _ _ _ hl, correctedRegion _ _ _ _ hl hh]

end Lvm6.KBB.Four.Fast
