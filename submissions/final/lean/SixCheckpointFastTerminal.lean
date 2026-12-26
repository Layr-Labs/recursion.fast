import SixCheckpointFastDot
import SixCheckpointFastClaims
import SixCheckpointChain
import Subfield32TwinVTwBF
import Lvm6VNine

section
-- SixCheckpointFastProgram
set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast

def fastFront (x : Hdr) (y : FE2) : VF (SpongeF × OutBF) :=
  VF.bind (fastSponge phiFast6 (FE2.ofE2 x.accIn.2) y) fun s =>
    VF.bind (fastTyped base6.Ti phiFast6G x y s.caller.2.2.wire) fun o => VF.pure (s,o)

def frontDec (p : SpongeF × OutBF) := (p.1.dec,outBD p.2)

theorem frontTwin (hg : guard6 = true) (x : Hdr) (y : FE2) :
    TwinF frontDec (front base6.Ti x y.toE2) (fastFront x y) := by
  let hi := instOkB_dep_fast hg x
  unfold front fastFront
  have h := spongeTwin base6.Ti phiFast6 hi.phi (FE2.ofE2 x.accIn.2) y
  rw [FE2.toE2_ofE2] at h
  exact twP_bind h fun s hs =>
    tw_bind (typedTwin base6.Ti hi.ok hi.lay phiFast6 hi.phi phiFast6G phiFast6G_eq x y _ hs) fun o => tw_pure rfl

def switch (sp : SlotClaimF) (w : BitClaimF) : VF FClaim :=
  VF.bind (fE2Sample gC1) fun mu => VF.bind (fFrobRounds 6) fun rl => VF.pure (frobClaimSF sp w mu rl)

theorem switchTwin (sp : SlotClaimF) (w : BitClaimF) :
    TwinF FClaim.dec (frobEndBSix sp.dec w.dec) (switch sp w) := by
  unfold frobEndBSix switch
  refine tw_bind (tw_e2Sample gC1) fun mu => twP_bind (tw_frobRounds 6) fun rl hl => tw_pure ?_
  rw [frobClaimSF_dec _ _ _ _ hl]
  unfold frobClaimSix
  have h : (fun z => FE2.toE2 (w.om.getD z 0)) = (fun z => (w.om.map FE2.toE2).getD z 0) :=
    funext fun z => toE2_getD w.om z
  rw [h]
  rfl

def fastPhase (x : Hdr) (y : FE2) : VF (FClaim × List FClaim) :=
  VF.bind (fastFront x y) fun p =>
  VF.bind (switch p.1.caller.2.2.slot (wBitOfFB p.2)) fun c => VF.pure (c,remaining base6.Ti p.1 p.2)

def phaseDec (o : FClaim × List FClaim) : PhaseOutput := (o.1.dec,o.2.map FClaim.dec)

theorem phaseTwin (hg : guard6 = true) (hc : regChkB base6.Ti = true) (x : Hdr) (y : FE2) :
    TwinF phaseDec (openingPhase base6.Ti x y.toE2) (fastPhase x y) := by
  unfold openingPhase fastPhase
  refine tw_bind (frontTwin hg x y) fun p => ?_
  have h := switchTwin p.1.caller.2.2.slot (wBitOfFB p.2)
  have hw : (wBitOfFB p.2).dec = PhB.wBitOf (outBD p.2) := by rw [wBitOfFB_eq, wBitOfF_dec]
  rw [hw] at h
  have he : endClaim (frontDec p).1.opening.2.2.2 = p.1.caller.2.2.slot.dec := rfl
  rw [he]
  refine tw_bind h fun c => tw_pure ?_
  exact Prod.ext rfl (remaining_dec _ (instOkB_dep_fast hg x).str hc p.1 p.2)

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

end Lvm6.KBB.Six.Fast

end

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm Lvm6.V

/-- The two scalar words used by the forward and reversed products. -/
structure SlotScalar where
  word : UInt64
  reversed : UInt64

def slotScalar (c : UInt64) : SlotScalar := ⟨c, rev64 c⟩

private def psiWords := psiTauTab.map fun t => slotScalar t.re.val

@[inline] def slotMul (c : SlotScalar) (v : GatherFactor) : U6 :=
  ⟨Nine.fast c.word v.re, 0, Nine.fast c.word v.mix,
    Nine.fast c.reversed v.reversedRe, 0, Nine.fast c.reversed v.reversedMix⟩

private theorem slotMul_eq (c : UInt64) (v : FE2) :
    slotMul (slotScalar c) (prepareGatherFactor v) = mKU c v := by
  simp only [slotMul,slotScalar,prepareGatherFactor,mKU,Nine.fast_eq]

private def lanePrepared (w : Array GatherFactor) (l k : Nat) : FE2 :=
  frobB k (sumU (fun z => slotMul (psiWords.getD (64*k+z) (slotScalar 0))
    (w.getD (64*l+z) (prepareGatherFactor 0))) 0 64)

private theorem mapGetD {α β : Type} (a : Array α) (f : α → β) (i : Nat) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  by_cases h : i < a.size <;> simp [Array.getD_eq_getD_getElem?,h]

private theorem lanePrepared_eq (w : Array FE2) (l k : Nat) :
    lanePrepared (w.map prepareGatherFactor) l k = laneUps w l k := by
  simp only [lanePrepared,laneUps,psiWords, mapGetD w prepareGatherFactor]
  congr 2
  funext z
  have hs := mapGetD psiTauTab (fun t => slotScalar t.re.val) (64*k+z) 0
  change (psiTauTab.map _).getD _ (slotScalar 0) = _ at hs
  rw [hs,slotMul_eq]

def slotTablePrepared (weights : Array FE2) : Array (Array FE2) :=
  let w := weights.map prepareGatherFactor
  (List.range 25).toArray.map fun l => (List.range 64).toArray.map fun k => lanePrepared w l k

private theorem slotTablePrepared_eq (w : Array FE2) : slotTablePrepared w = slotLaneTab w := by
  simp only [slotTablePrepared, slotLaneTab, lanePrepared_eq]

/-- Precompute the row and column corrections for pairs of carry-less products. -/
@[inline] private def rowPair (a b : SlotScalar) : U6 :=
  let v := Nine.fast a.word b.word
  let r := Nine.fast a.reversed b.reversed
  ⟨v, 0, v, r, 0, r⟩

@[inline] private def columnPair (x y : GatherFactor) : U6 :=
  ⟨Nine.fast x.re y.re, 0, Nine.fast x.mix y.mix,
    Nine.fast x.reversedRe y.reversedRe, 0, Nine.fast x.reversedMix y.reversedMix⟩

@[inline] private def crossPair (a b : SlotScalar) (x y : GatherFactor) : U6 :=
  ⟨Nine.fast (a.word ^^^ y.re) (b.word ^^^ x.re), 0,
    Nine.fast (a.word ^^^ y.mix) (b.word ^^^ x.mix),
    Nine.fast (a.reversed ^^^ y.reversedRe) (b.reversed ^^^ x.reversedRe), 0,
    Nine.fast (a.reversed ^^^ y.reversedMix) (b.reversed ^^^ x.reversedMix)⟩

private theorem pairTerms (a b : SlotScalar) (x y : GatherFactor) :
    (((crossPair a b x y).add (rowPair a b)).add (columnPair x y)) =
      (slotMul a x).add (slotMul b y) := by
  simp only [crossPair, rowPair, columnPair, U6.add, slotMul, Nine.pairProducts, UInt64.xor_zero]

private theorem sumWords (f : Nat → U6) (n : Nat) :
    sumU f 0 n = ∑ i ∈ Finset.range n, (f i).fin := by
  simp only [sumU_eq, Nat.sub_zero, ← List.range_eq_range', ← Lvm.E2V.sumF_eq_sum, Lvm.E2V.sumF_map_range]

private theorem sumPairs (f : Nat → FE2) (n : Nat) :
    ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) = ∑ i ∈ Finset.range (2*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private def pairBias (a : Nat → SlotScalar) : FE2 :=
  sumU (fun j => rowPair (a (2*j)) (a (2*j+1))) 0 32

@[inline] private def inputBias (w : Nat → GatherFactor) : FE2 :=
  sumU (fun j => columnPair (w (2*j)) (w (2*j+1))) 0 32

@[inline] private def pairDot (a : Nat → SlotScalar) (w : Nat → GatherFactor) : FE2 :=
  sumU (fun j => crossPair (a (2*j)) (a (2*j+1)) (w (2*j)) (w (2*j+1))) 0 32

private theorem pairDot_eq (a : Nat → SlotScalar) (w : Nat → GatherFactor) :
    pairDot a w + pairBias a + inputBias w = sumU (fun z => slotMul (a z) (w z)) 0 64 := by
  simp only [pairDot, pairBias, inputBias, sumWords, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range 32,
        ((slotMul (a (2*j)) (w (2*j))).fin + (slotMul (a (2*j+1)) (w (2*j+1))).fin) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← fin_add, ← fin_add, pairTerms, fin_add]
    _ = _ := sumPairs (fun z => (slotMul (a z) (w z)).fin) 32

@[inline] private def scalarRow (k z : Nat) : SlotScalar := psiWords.getD (64*k+z) (slotScalar 0)
@[inline] private def gatherRow (ws : Array GatherFactor) (l z : Nat) := ws.getD (64*l+z) (prepareGatherFactor 0)

private def rowBiases : Array FE2 := Array.ofFn (n := 64) fun k => pairBias (scalarRow k.val)

private def pairLane (ws : Array GatherFactor) (l : Nat) : Array FE2 :=
  let w := gatherRow ws l
  let b := inputBias w
  (List.range 64).toArray.map fun k =>
    frobB k (pairDot (scalarRow k) w + rowBiases.getD k 0 + b)

def pairedTable (weights : Array FE2) : Array (Array FE2) :=
  let ws := weights.map prepareGatherFactor
  (List.range 25).toArray.map (pairLane ws)

private theorem pairedTable_eq (weights : Array FE2) : pairedTable weights = slotTablePrepared weights := by
  unfold pairedTable slotTablePrepared
  dsimp only
  apply congrArg (fun f : Nat → Array FE2 => (List.range 25).toArray.map f)
  funext l
  unfold pairLane
  apply Array.ext
  · simp
  · intro j h h'
    have hj : j < 64 := by simpa using h
    have hr : j < rowBiases.size := by simpa [rowBiases] using hj
    simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hr, Option.getD_some]
    change frobB j (pairDot (scalarRow j) _ + rowBiases[j] + _) = _
    rw [show rowBiases[j] = pairBias (scalarRow j) by simp [rowBiases], pairDot_eq]
    rfl

theorem pairedCoefficient (w : Array FE2) {l k : ℕ} (hl : l < 25) (hk : k < 64) :
    ((pairedTable w).getD l #[]).getD k 0 =
      (FrobK.upsF ((List.range 64).map fun z => w.getD (64*l+z) 0)).getD k 0 := by
  rw [pairedTable_eq,slotTablePrepared_eq,slotLaneTab_getD w hl hk]

def preparedDot8 (sp : SlotClaimF) (cf lo : List FE2) (hiTab sPA : Array FE2) : FE2 :=
  let u := pairedTable sp.w
  let a := conjTab (padAF sp.a)
  let e := conjTab ((List.range 6).map fun m => segmentWeightF sp.rs m)
  sumRangeFE2 64 (slotTermK u a e cf lo hiTab sPA)

theorem preparedDot8_eq (sp : SlotClaimF) (cf lo : List FE2) (hiTab sPA : Array FE2) :
    preparedDot8 sp cf lo hiTab sPA = slotDot8 sp cf lo hiTab sPA := by
  simp only [preparedDot8,slotDot8,pairedTable_eq,slotTablePrepared_eq]

end Lvm6.Subfield32.Fast

namespace Lvm6.KBB.Six.Fast
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3 Lvm6.V Lvm6.Ty Lvm6.PhB Lvm6.VBMulti Lvm6.Subfield32.Fast Finset

abbrev PointValue := List FE2 × FE2

def terminal (c0 c1 : PointValue) (p : SpongeF × OutBF) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2) :
    VF Bool :=
  let sp := p.1.caller.2.2.slot
  let w := wBitOfFB p.2
  let head := p.1.caller.2.2.head
  let a := p.1.caller.2.2.acc
  let cs := accCoefficients a
  let eqs := eqArrB 7 a.zs
  let cf := cfListB (rl.map Prod.snd)
  let planes := List.zipWith m2B (List.zipWith m2B cf (FrobK.frobPowsF 64 mu)) (upsFB w.om)
  let value := dotF (powersF gamma 7) [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.v + mu * w.v),
    head.cout,0,leafValue a cs eqs,sumF p.2.rv]
  fWhirPBD (fun lo hi s sA =>
    let hiTab := eqKernelAFB hi
    let sPA := pushSA sA
    let sP := sPA.toList
    let d0 := pcDot8Safe c0.1 lo hi s sA
    let d1 := pcDot8Safe c1.1 lo hi s sA
    let dF := preparedDot8 sp cf lo hiTab sPA + ringDot8 w.pt planes lo hi s sA
    let dM := sharedMiddle p.1.caller.1 head.sl lo hi hiTab sP sA sPA
    let dK := cLinkDot8D p.1.link lo hi hiTab s sP sA sPA
    let dA := leafDotTab cs eqs lo hi sA
    let dR := regionDot p.2 lo hi hiTab s sA
    dotF (powersF gamma 7) [d0,d1,dF,dM,dK,dA,dR]) value

private theorem batchDot (gamma : FE2) (cs : List FClaim) (lo hi s : List FE2) :
    dot8 (batchF gamma cs).f lo hi s =
      dotF (powersF gamma cs.length) (cs.map fun c => dot8 c.f lo hi s) := by
  have hz : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF gamma cs.length) cs 0 (fun _ => 0) hz

theorem terminal_eq (c0 c1 : PointValue) (p : SpongeF × OutBF) (mu : FE2) (rl : List (FE2 × FE2)) (gamma : FE2) :
    terminal c0 c1 p mu rl gamma =
      let f := frobClaimSF p.1.caller.2.2.slot (wBitOfFB p.2) mu rl
      let c := batchF gamma (pcFB c0 :: pcFB c1 :: f :: remaining base6.Ti p.1 p.2)
      fWhirPB c.f c.v := by
  dsimp only
  unfold terminal
  simp only [leafValue_eq,leafDotTab_eq,sharedMiddle_eq]
  rw [← fWhirPBB_eq]
  refine fWhirPBD_eq _ _ _ fun lo hi s hl hh => ?_
  rw [batchDot]
  simp only [preparedDot8_eq]
  change dotF (powersF gamma 7) _ = dotF (powersF gamma 7) _
  apply congrArg (dotF (powersF gamma 7))
  simp only [remaining,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨pcDot8Safe_eq _ _ _ _ hl hh,pcDot8Safe_eq _ _ _ _ hl hh,
    slotFrobDot8_eq _ _ _ _ _ _ _ hl hh,middleDot_eq _ _ _ _ _ _ hl hh,?_,leafDot_eq _ _ _ _ hl,
    regionDot_eq _ _ _ _ hl hh⟩
  rw [← cLinkDFB_eq]
  exact cLinkDot8D_eq _ _ _ _ _ hl hh rfl

def directProgram (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (fastFront x y) fun p =>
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

end Lvm6.KBB.Six.Fast
