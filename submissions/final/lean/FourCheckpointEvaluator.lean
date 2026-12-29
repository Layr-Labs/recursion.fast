import SixCheckpointFastClaims
import SixCheckpointChain
import Subfield32TwinVTwBF
import SixCheckpointFastDot
import Lvm6VNine
import FourCheckpointSwitch

-- SixCheckpointFastProgram.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
def fastFront (x:Hdr) (y:FE2):VF (SpongeF × OutBF) :=
  VF.bind (fastSponge phiFast6 (FE2.ofE2 x.accIn.2) y) fun s =>
    VF.bind (fastTyped base6.Ti phiFast6G x y s.caller.2.2.wire) fun o => VF.pure (s,o)
def frontDec (p:SpongeF × OutBF):=(p.1.dec,outBD p.2)
theorem frontTwin (hg:guard6=true) (x:Hdr) (y:FE2) :
    TwinF frontDec (front base6.Ti x y.toE2) (fastFront x y):=by
  let hi:=instOkB_dep_fast hg x
  unfold front fastFront
  have h:=spongeTwin base6.Ti phiFast6 hi.phi (FE2.ofE2 x.accIn.2) y
  rw [FE2.toE2_ofE2] at h
  exact twP_bind h fun s hs =>
    tw_bind (typedTwin base6.Ti hi.ok hi.lay phiFast6 hi.phi phiFast6G phiFast6G_eq x y _ hs) fun o => tw_pure rfl
def switch (sp:SlotClaimF) (w:BitClaimF):VF FClaim :=
  VF.bind (fE2Sample gC1) fun mu => VF.bind (fFrobRounds 6) fun rl => VF.pure (frobClaimSF sp w mu rl)
theorem switchTwin (sp:SlotClaimF) (w:BitClaimF) :
    TwinF FClaim.dec (frobEndBSix sp.dec w.dec) (switch sp w):=by
  unfold frobEndBSix switch
  refine tw_bind (tw_e2Sample gC1) fun mu => twP_bind (tw_frobRounds 6) fun rl hl => tw_pure ?_
  rw [frobClaimSF_dec _ _ _ _ hl]
  unfold frobClaimSix
  have h:(fun z => FE2.toE2 (w.om.getD z 0))=(fun z => (w.om.map FE2.toE2).getD z 0) :=
    funext fun z => toE2_getD w.om z
  rw [h]
  rfl
def fastPhase (x:Hdr) (y:FE2):VF (FClaim × List FClaim) :=
  VF.bind (fastFront x y) fun p =>
  VF.bind (switch p.1.caller.2.2.slot (wBitOfFB p.2)) fun c => VF.pure (c,remaining base6.Ti p.1 p.2)
def phaseDec (o:FClaim × List FClaim):PhaseOutput:=(o.1.dec,o.2.map FClaim.dec)
theorem phaseTwin (hg:guard6=true) (hc:regChkB base6.Ti=true) (x:Hdr) (y:FE2) :
    TwinF phaseDec (openingPhase base6.Ti x y.toE2) (fastPhase x y):=by
  unfold openingPhase fastPhase
  refine tw_bind (frontTwin hg x y) fun p => ?_
  have h:=switchTwin p.1.caller.2.2.slot (wBitOfFB p.2)
  have hw:(wBitOfFB p.2).dec=PhB.wBitOf (outBD p.2):=by rw [wBitOfFB_eq,wBitOfF_dec]
  rw [hw] at h
  have he:endClaim (frontDec p).1.opening.2.2.2=p.1.caller.2.2.slot.dec:=rfl
  rw [he]
  refine tw_bind h fun c => tw_pure ?_
  exact Prod.ext rfl (remaining_dec _ (instOkB_dep_fast hg x).str hc p.1 p.2)
def simpleRest (x:Hdr) (y:FE2) (c0 c1:FClaim):VF Bool :=
  VF.bind (fastPhase x y) fun o =>
  VF.bind (fRingPhaseB P17B o.1 (c0 :: c1 :: o.2)) fun cl => fWhirPB cl.f cl.v
def simpleProgram (x:Hdr):VF Bool :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c => simpleRest x y c.1 c.2
theorem programTwin (hg:guard6=true) (hc:regChkB base6.Ti=true) (xs:List UInt8) :
    TwinF id (prog base6.Ti xs) (simpleProgram (hdrView P17B xs)):=by
  unfold prog simpleProgram
  refine tw_bind tw_e2Read fun y => tw_bindRA tw_commitB commitB_ma fun c hpair => ?_
  unfold rest simpleRest
  refine tw_bindRA (phaseTwin hg hc _ _) (phaseMA _ _ _) fun o ho => ?_
  have hr:=tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
  simp only [List.map_cons] at hr
  exact tw_bindRA hr (ringPhaseB_ma P17B _ _ ho.1 (batch_ma ho hpair.1 hpair.2)) fun cl hcl =>
    tw_whirPB cl hcl
noncomputable def decisionSpec (π:ByteArray) (acc:List NV):Bool :=
  V.replay (prog base6.Ti ((bl π).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val π)).reverse
theorem decisionOfProgram {program:Hdr→VF Bool} (h : ∀ x,program x=simpleProgram x)
    (hg:guard6=true) (hc:regChkB base6.Ti=true) (π:ByteArray) (acc:List NV) :
    (match program (hdrView P17B (hdrBytesB π)) π acc.reverse with
      | some (b,[]) => b | _ => false)=decisionSpec π acc:=by
  unfold decisionSpec
  rw [h,replay_eq,← List.map_reverse,← hdrBytesB_eq]
  have ht:=programTwin hg hc (hdrBytesB π) π acc.reverse
  revert ht
  generalize simpleProgram (hdrView P17B (hdrBytesB π)) π acc.reverse=u
  generalize replayP (prog base6.Ti (hdrBytesB π)) (acc.reverse.map (NV.val π))=w
  intro ht
  cases ht with
  | none => rfl
  | some ht =>
    obtain ⟨hb,hr⟩:=ht
    rename_i b a
    obtain ⟨b1,b2⟩:=b
    obtain ⟨a1,a2⟩:=a
    simp only [id] at hb hr
    subst hb hr
    cases b2 <;> rfl
end Lvm6.KBB.Six.Fast
end

-- SixCheckpointFastTerminal.lean
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm Lvm6.V
structure SlotScalar where
  word:UInt64
  reversed:UInt64
def slotScalar (c:UInt64):SlotScalar:=⟨c,rev64 c⟩
private def psiWords:=psiTauTab.map fun t => slotScalar t.re.val
@[inline] def slotMul (c:SlotScalar) (v:GatherFactor):U6 :=
  ⟨Nine.fast c.word v.re,0,Nine.fast c.word v.mix,
    Nine.fast c.reversed v.reversedRe,0,Nine.fast c.reversed v.reversedMix⟩
private theorem slotMul_eq (c:UInt64) (v:FE2) :
    slotMul (slotScalar c) (prepareGatherFactor v)=mKU c v:=by
  simp only [slotMul,slotScalar,prepareGatherFactor,mKU]
private def lanePrepared (w:Array GatherFactor) (l k:Nat):FE2 :=
  frobB k (sumU (fun z => slotMul (psiWords.getD (64*k+z) (slotScalar 0))
    (w.getD (64*l+z) (prepareGatherFactor 0))) 0 64)
private theorem mapGetD {α β:Type} (a:Array α) (f:α→β) (i:Nat) (d:α) :
    (a.map f).getD i (f d)=f (a.getD i d):=by
  by_cases h:i < a.size <;> simp [Array.getD_eq_getD_getElem?,h]
private theorem lanePrepared_eq (w:Array FE2) (l k:Nat) :
    lanePrepared (w.map prepareGatherFactor) l k=laneUps w l k:=by
  simp only [lanePrepared,laneUps,psiWords,mapGetD w prepareGatherFactor]
  apply congrArg (frobB k)
  apply congrArg (fun f => sumU f 0 64)
  funext z
  have hs:=mapGetD psiTauTab (fun t => slotScalar t.re.val) (64*k+z) 0
  change (psiTauTab.map _).getD _ (slotScalar 0)=_ at hs
  rw [hs,slotMul_eq]
def slotTablePrepared (weights:Array FE2):Array (Array FE2) :=
  let w:=weights.map prepareGatherFactor
  (List.range 25).toArray.map fun l => (List.range 64).toArray.map fun k => lanePrepared w l k
private theorem slotTablePrepared_eq (w:Array FE2):slotTablePrepared w=slotLaneTab w:=by
  simp only [slotTablePrepared,slotLaneTab,lanePrepared_eq]
@[inline] private def rowPair (a b:SlotScalar):U6 :=
  let v:=Nine.fast a.word b.word
  let r:=Nine.fast a.reversed b.reversed
  ⟨v,0,v,r,0,r⟩
@[inline] private def columnPair (x y:GatherFactor):U6 :=
  ⟨Nine.fast x.re y.re,0,Nine.fast x.mix y.mix,
    Nine.fast x.reversedRe y.reversedRe,0,Nine.fast x.reversedMix y.reversedMix⟩
@[inline] private def crossPair (a b:SlotScalar) (x y:GatherFactor):U6 :=
  ⟨Nine.fast (a.word ^^^ y.re) (b.word ^^^ x.re),0,
    Nine.fast (a.word ^^^ y.mix) (b.word ^^^ x.mix),
    Nine.fast (a.reversed ^^^ y.reversedRe) (b.reversed ^^^ x.reversedRe),0,
    Nine.fast (a.reversed ^^^ y.reversedMix) (b.reversed ^^^ x.reversedMix)⟩
private theorem pairTerms (a b:SlotScalar) (x y:GatherFactor) :
    (((crossPair a b x y).add (rowPair a b)).add (columnPair x y)) =
      (slotMul a x).add (slotMul b y):=by
  simp only [crossPair,rowPair,columnPair,U6.add,slotMul,Nine.pairProducts,UInt64.xor_zero]
private theorem sumWords (f:Nat→U6) (n:Nat) :
    sumU f 0 n = ∑ i∈Finset.range n,(f i).fin:=by
  simp only [sumU_eq,Nat.sub_zero,← List.range_eq_range',← Lvm.E2V.sumF_eq_sum,Lvm.E2V.sumF_map_range]
private theorem sumPairs (f:Nat→FE2) (n:Nat) :
    ∑ i∈Finset.range n,(f (2*i) + f (2*i+1)) = ∑ i∈Finset.range (2*n),f i:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
private def pairBias (a:Nat→SlotScalar):FE2 :=
  sumU (fun j => rowPair (a (2*j)) (a (2*j+1))) 0 32
@[inline] private def inputBias (w:Nat→GatherFactor):FE2 :=
  sumU (fun j => columnPair (w (2*j)) (w (2*j+1))) 0 32
-- Prepare the two coefficients of each pair once. The same 64 rows
-- are used across all 25 lanes, and each input pair is shared by the rows.
private def pairs {α:Type} (a:Nat→α) : Array (α × α) :=
  (Array.range 32).map fun j => (a (2*j),a (2*j+1))

@[inline] private def crossSum (a:Array (SlotScalar × SlotScalar))
    (w:Array (GatherFactor × GatherFactor)) : FE2 :=
  if h:32 ≤ a.size ∧ 32 ≤ w.size then
    sumU (fun j =>
      if hj:j<32 then
        let x:=a[j]'(by omega)
        let y:=w[j]'(by omega)
        crossPair x.1 x.2 y.1 y.2
      else U6.zero) 0 32
  else 0

private def pairDot (a:Nat→SlotScalar) (w:Nat→GatherFactor):FE2 :=
  crossSum (pairs a) (pairs w)

private theorem pairDot_eq (a:Nat→SlotScalar) (w:Nat→GatherFactor) :
    pairDot a w + pairBias a + inputBias w=sumU (fun z => slotMul (a z) (w z)) 0 64:=by
  have dot : pairDot a w = sumU (fun j => crossPair (a (2*j)) (a (2*j+1))
      (w (2*j)) (w (2*j+1))) 0 32 := by
    simp only [pairDot,crossSum,pairs,Array.size_map,Array.size_range,le_refl,and_self,↓reduceDIte,
      sumU_eq,Nat.sub_zero,←List.range_eq_range']
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simp [List.mem_range.mp hj]
  rw [dot]
  simp only [pairBias,inputBias,sumWords,← Finset.sum_add_distrib]
  calc
    _ = ∑ j∈Finset.range 32,
        ((slotMul (a (2*j)) (w (2*j))).fin + (slotMul (a (2*j+1)) (w (2*j+1))).fin):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [← fin_add,← fin_add,pairTerms,fin_add]
    _=_:=sumPairs (fun z => (slotMul (a z) (w z)).fin) 32
@[inline] private def scalarRow (k z:Nat):SlotScalar:=psiWords.getD (64*k+z) (slotScalar 0)
@[inline] private def gatherRow (ws:Array GatherFactor) (l z:Nat):=ws.getD (64*l+z) (prepareGatherFactor 0)
private def rowBiases:Array FE2:=Array.ofFn (n:=64) fun k => pairBias (scalarRow k.val)
private def scalarPairs := Array.ofFn (n:=64) fun k => pairs (scalarRow k.val)
-- The iterated Frobenius only needs the two limbs of its current input.
-- Keep them as words until the last square.
private def frobeniusWords : Nat → UInt64 → UInt64 → FE2
  | 0, a, b => ⟨⟨a⟩,⟨b⟩⟩
  | k+1, a, b =>
    let s := FK.reduce (FK.spread b) (FK.spread (b >>> 32))
    let t := FK.reduce (FK.spread a) (FK.spread (a >>> 32))
    frobeniusWords k (t ^^^ s) (Lvm.Typed.KT.mulXw s)

private theorem frobeniusWords_eq (k:Nat) (x:FE2) :
    frobeniusWords k x.re.val x.im.val = frobB k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [frobB,← ih]
    rfl

-- The row and the column share each pair across 25 and 64
-- contractions, respectively. Keep the words together in one record.
private structure RowWords where
  a : UInt64
  b : UInt64
  ra : UInt64
  rb : UInt64
  deriving Inhabited

private structure ColWords where
  x : UInt64
  y : UInt64
  xm : UInt64
  ym : UInt64
  rx : UInt64
  ry : UInt64
  rxm : UInt64
  rym : UInt64
  deriving Inhabited

@[inline] private def rowWords (p:SlotScalar × SlotScalar) : RowWords :=
  ⟨p.1.word,p.2.word,p.1.reversed,p.2.reversed⟩

@[inline] private def colWords (p:GatherFactor × GatherFactor) : ColWords :=
  ⟨p.1.re,p.2.re,p.1.mix,p.2.mix,p.1.reversedRe,p.2.reversedRe,
    p.1.reversedMix,p.2.reversedMix⟩

private def wordRows := scalarPairs.map fun r => r.map rowWords

@[inline] private def wordCross (p:RowWords) (q:ColWords) : U6 :=
  ⟨Nine.fast (p.a ^^^ q.y) (p.b ^^^ q.x),0,
    Nine.fast (p.a ^^^ q.ym) (p.b ^^^ q.xm),
    Nine.fast (p.ra ^^^ q.ry) (p.rb ^^^ q.rx),0,
    Nine.fast (p.ra ^^^ q.rym) (p.rb ^^^ q.rxm)⟩

-- Accumulate on the four live limbs. The imaginary product is zero
-- because the row entries belong to the base field.
private def wordLoop (a : @& Array RowWords) (b : @& Array ColWords)
    (j : Nat) (l m h t : UInt64) : U6 :=
  if j<32 then
    let v := wordCross a[j]! b[j]!
    wordLoop a b (j+1) (l ^^^ v.l0) (m ^^^ v.lm) (h ^^^ v.h0) (t ^^^ v.hm)
  else ⟨l,0,m,h,0,t⟩
termination_by 32-j

private theorem wordLoop_eq (a : Array RowWords) (b : Array ColWords)
    (ha : 32 ≤ a.size) (hb : 32 ≤ b.size) (j : Nat) (l m h t : UInt64) :
    wordLoop a b j l m h t =
      goSumU (fun i => if hi : i<32 then wordCross (a[i]'(by omega)) (b[i]'(by omega))
        else U6.zero) j 32 l 0 m h 0 t := by
  rw [wordLoop,goSumU]
  by_cases hj : j<32
  · simp only [hj,↓reduceDIte,↓reduceIte,getElem!_pos a j (by omega),getElem!_pos b j (by omega)]
    rw [wordLoop_eq a b ha hb]
    simp only [wordCross,UInt64.zero_xor]
  · simp only [hj,↓reduceDIte,↓reduceIte]
termination_by 32-j

@[inline] private def dotWords (a:Array RowWords) (w:Array ColWords) : FE2 :=
  if 32 ≤ a.size ∧ 32 ≤ w.size then (wordLoop a w 0 0 0 0 0).fin else 0

private theorem dotWords_eq (a:Array (SlotScalar × SlotScalar)) (w:Array (GatherFactor × GatherFactor)) :
    dotWords (a.map rowWords) (w.map colWords)=crossSum a w := by
  simp only [dotWords,crossSum,Array.size_map]
  split
  · rename_i h
    rw [wordLoop_eq _ _ (by simpa using h.1) (by simpa using h.2)]
    unfold sumU
    congr 2
    funext j
    split <;> simp only [*,Array.getElem_map]
    rfl
  · rfl

private theorem wordRows_eq (k:Nat) :
    wordRows.getD k #[] = (scalarPairs.getD k #[]).map rowWords := by
  simpa [wordRows] using mapGetD scalarPairs (fun r => r.map rowWords) k #[]

private def pairLane (ws:Array GatherFactor) (l:Nat):Array FE2 :=
  let w:=gatherRow ws l
  let b:=inputBias w
  let col:=(pairs w).map colWords
  (List.range 64).toArray.map fun k =>
    let v := dotWords (wordRows.getD k #[]) col + rowBiases.getD k 0 + b
    frobeniusWords k v.re.val v.im.val
def pairedTable (weights:Array FE2):Array (Array FE2) :=
  let ws:=weights.map prepareGatherFactor
  (List.range 25).toArray.map (pairLane ws)
private theorem pairedTable_eq (weights:Array FE2):pairedTable weights=slotTablePrepared weights:=by
  unfold pairedTable slotTablePrepared
  dsimp only
  apply congrArg (fun f:Nat→Array FE2 => (List.range 25).toArray.map f)
  funext l
  unfold pairLane
  apply Array.ext
  · simp
  · intro j h h'
    have hj:j < 64:=by simpa using h
    have hr:j < rowBiases.size:=by simpa [rowBiases] using hj
    simp only [Array.getElem_map,List.getElem_toArray,List.getElem_range,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hr,Option.getD_some]
    rw [frobeniusWords_eq,←Array.getD_eq_getD_getElem?,wordRows_eq,dotWords_eq]
    simp only [Array.getD_eq_getD_getElem?]
    rw [show (scalarPairs[j]?).getD #[]=pairs (scalarRow j) by
      simp [Array.getD_eq_getD_getElem?,scalarPairs,hj]]
    change frobB j (pairDot (scalarRow j) _ + rowBiases[j] + _)=_
    rw [show rowBiases[j]=pairBias (scalarRow j) by simp [rowBiases],pairDot_eq]
    rfl
theorem pairedCoefficient (w:Array FE2) {l k:ℕ} (hl:l < 25) (hk:k < 64) :
    ((pairedTable w).getD l #[]).getD k 0 =
      (FrobK.upsF ((List.range 64).map fun z => w.getD (64*l+z) 0)).getD k 0:=by
  rw [pairedTable_eq,slotTablePrepared_eq,slotLaneTab_getD w hl hk]
def preparedDot8 (sp:SlotClaimF) (cf lo:List FE2) (hiTab sPA:Array FE2):FE2 :=
  let u:=pairedTable sp.w
  let a:=conjTab (padAF sp.a)
  let e:=conjTab ((List.range 6).map fun m => segmentWeightF sp.rs m)
  sumRangeFE2 64 (slotTermK u a e cf lo hiTab sPA)
theorem preparedDot8_eq (sp:SlotClaimF) (cf lo:List FE2) (hiTab sPA:Array FE2) :
    preparedDot8 sp cf lo hiTab sPA=slotDot8 sp cf lo hiTab sPA:=by
  simp only [preparedDot8,slotDot8,pairedTable_eq,slotTablePrepared_eq]
end Lvm6.Subfield32.Fast
namespace Lvm6.KBB.Six.Fast
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3 Lvm6.V Lvm6.Ty Lvm6.PhB Lvm6.VBMulti Lvm6.Subfield32.Fast Finset
abbrev PointValue:=List FE2 × FE2
def terminal (c0 c1:PointValue) (p:SpongeF × OutBF) (mu:FE2) (rl:List (FE2 × FE2)) (gamma:FE2) :
    VF Bool :=
  let sp:=p.1.caller.2.2.slot
  let w:=wBitOfFB p.2
  let head:=p.1.caller.2.2.head
  let a:=p.1.caller.2.2.acc
  let cs:=accCoefficients a
  let eqs:=eqArrB 7 a.zs
  let cf:=cfListB (rl.map Prod.snd)
  let planes:=List.zipWith m2B (List.zipWith m2B cf (FrobK.frobPowsF 64 mu)) (upsFB w.om)
  let value:=dotF (powersF gamma 7) [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.v + mu * w.v),
    head.cout,0,leafValue a cs eqs,sumF p.2.rv]
  fWhirPBD (fun lo hi s sA =>
    let hiTab:=eqKernelAFB hi
    let sPA:=pushSA sA
    let sP:=sPA.toList
    let d0:=pcDot8Safe c0.1 lo hi s sA
    let d1:=pcDot8Safe c1.1 lo hi s sA
    let dF:=preparedDot8 sp cf lo hiTab sPA + ringDot8 w.pt planes lo hi s sA
    let dM:=sharedMiddle p.1.caller.1 head.sl lo hi hiTab sP sA sPA
    let dK:=cLinkDot8D p.1.link lo hi hiTab s sP sA sPA
    let dA:=leafDotTab cs eqs lo hi sA
    let dR:=regionDot p.2 lo hi hiTab s sA
    dotF (powersF gamma 7) [d0,d1,dF,dM,dK,dA,dR]) value
private theorem batchDot (gamma:FE2) (cs:List FClaim) (lo hi s:List FE2) :
    dot8 (batchF gamma cs).f lo hi s =
      dotF (powersF gamma cs.length) (cs.map fun c => dot8 c.f lo hi s):=by
  have hz:(0:FE2)=dot8 (fun _ => 0) lo hi s:=by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF gamma cs.length) cs 0 (fun _ => 0) hz
theorem terminal_eq (c0 c1:PointValue) (p:SpongeF × OutBF) (mu:FE2) (rl:List (FE2 × FE2)) (gamma:FE2) :
    terminal c0 c1 p mu rl gamma =
      let f:=frobClaimSF p.1.caller.2.2.slot (wBitOfFB p.2) mu rl
      let c:=batchF gamma (pcFB c0 :: pcFB c1 :: f :: remaining base6.Ti p.1 p.2)
      fWhirPB c.f c.v:=by
  dsimp only
  unfold terminal
  simp only [leafValue_eq,leafDotTab_eq,sharedMiddle_eq]
  rw [← fWhirPBB_eq]
  refine fWhirPBD_eq _ _ _ fun lo hi s hl hh => ?_
  rw [batchDot]
  simp only [preparedDot8_eq]
  change dotF (powersF gamma 7) _=dotF (powersF gamma 7) _
  apply congrArg (dotF (powersF gamma 7))
  simp only [remaining,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨pcDot8Safe_eq _ _ _ _ hl hh,pcDot8Safe_eq _ _ _ _ hl hh,
    slotFrobDot8_eq _ _ _ _ _ _ _ hl hh,middleDot_eq _ _ _ _ _ _ hl hh,?_,leafDot_eq _ _ _ _ hl,
    regionDot_eq _ _ _ _ hl hh⟩
  rw [← cLinkDFB_eq]
  exact cLinkDot8D_eq _ _ _ _ _ hl hh rfl
def directProgram (x:Hdr):VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (fastFront x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT=true ∧
      Params17BS.batchT≤2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => terminal c.1 c.2 p mu rl (v.getD 0 0)
theorem direct_eq (x:Hdr):directProgram x=simpleProgram x:=by
  unfold directProgram simpleProgram
  rw [← fCommitBB_eq]
  unfold fCommitBD fCommitBB simpleRest fastPhase switch fRingPhaseB claimOfBHF
  simp only [vf_bind_assoc,vf_bind_pure_left,vf_bind_guard_left]
  refine vf_bind_congr _ fun y => vf_bind_congr _ fun _ => vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z => vf_bind_congr _ fun y0 => vf_bind_congr _ fun y1 =>
    vf_bind_congr _ fun p => vf_bind_congr _ fun mu => vf_bind_congr _ fun rl =>
    vf_guard_congr _ (vf_bind_congr _ fun v => ?_)
  exact terminal_eq _ _ _ _ _ _
def decision (π:ByteArray) (acc:List NV):Bool :=
  match directProgram (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b,[]) => b
  | _ => false
theorem decision_eq (hg:guard6=true) (hc:regChkB base6.Ti=true) :
    decision=decisionSpec:=funext fun π => funext fun acc => decisionOfProgram direct_eq hg hc π acc
end Lvm6.KBB.Six.Fast
end

-- FourCheckpointEvaluator.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.V Lvm6.Subfield32.Fast Finset
def columnWeight (r:List FE2) (s:ℕ) (w:ℕ→FE2) (X:List FE2):FE2 :=
  ∑ l∈range 25,w l * physicalLane r s l X
def stateDot (rows:StateRows) (high:Array FE2) (part:StatePart) (slot:ℕ):FE2 :=
  m2B (high.getD (slot/8) 0) ((rows.read part).getD (slot%8) 0)
def segmentDot (s:ℕ) (r lo hi:List FE2) (poly high:Array FE2) (rows:StateRows)
    (w:ℕ→FE2):FE2 :=
  if s=4 then
    (sumRangeFE2 25 fun l => m2B (w l)
      (stateDot rows high .output (200+l) + stateDot rows high .shifted l)) +
    m2B (halfSelHi r hi) (messageDot (r.take 12) lo poly w)
  else sumRangeFE2 25 fun l => m2B (w l) (stateDot rows high .checkpoint (25*s+l))
private theorem stateDot_eq (r lo hi s:List FE2) (part:StatePart) (slot:ℕ) (hs:slot<225)
    (hr:r.length=13) (hlo:lo.length=8) (hhi:hi.length=6) :
    stateDot (pointRows r lo (pushSA s.toArray)) (eqKernelAFB hi) part slot =
      dot8 (stateWeight part slot r) lo hi s:=by
  rw [← stateTerminal _ _ hs _ _ _ _ hr hlo]
  unfold stateDot
  rw [eqAtFB_eq,eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (by rw [hhi]; omega)]
private theorem messages_eq (r:List FE2) (w:ℕ→FE2) (X:List FE2) :
    (∑ l∈range 25,w l * (if l<17 then messageLane r l X else 0))=streamWeight r w X:=by
  rw [show 25=17+8 from rfl,sum_range_add]
  rw [sum_eq_zero (s:=range 8) (fun l _ => by rw [if_neg (by omega),mul_zero]),add_zero]
  have peel:(∑ l∈range 17,w l * (if l<17 then messageLane r l X else 0)) =
      ∑ l∈range 17,w l * messageLane r l X:=by
    exact sum_congr rfl fun l hl => by rw [if_pos (mem_range.mp hl)]
  rw [peel]
  unfold messageLane streamWeight
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
  ring
theorem segmentDot_eq (idx:ℕ) (hidx:idx<5) (r lo hi s:List FE2) (w:ℕ→FE2)
    (hr:r.length=13) (hlo:lo.length=8) (hhi:hi.length=6) :
    segmentDot idx r lo hi s.toArray (eqKernelAFB hi) (pointRows r lo (pushSA s.toArray)) w =
      dot8 (columnWeight r idx w) lo hi s:=by
  unfold segmentDot columnWeight
  by_cases hv:idx=4
  swap
  · simp only [hv,ite_false,sumRangeFE2_eq,m2B_mul,physicalLane,dot8_finsum,dot8_mul_left]
    exact sum_congr rfl fun l hl => congrArg (w l * ·)
      (stateDot_eq _ _ _ _ _ _ (by have:=mem_range.mp hl; omega) hr hlo hhi)
  have he (X:List FE2) : ∑ l∈range 25,w l * physicalLane r idx l X =
      (∑ l∈range 25,w l * (stateWeight .output (200+l) r X + stateWeight .shifted l r X)) +
        streamWeight r w X:=by
    simp only [physicalLane,hv,ite_true,mul_add,sum_add_distrib,messages_eq]
  rw [funext he,dot8_add,if_pos hv,messageTerminal r lo hi s w hr hlo]
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left,dot8_add]
  apply congrArg (· + _)
  refine sum_congr rfl fun l hl => congrArg (w l * ·) ?_
  have hl':=mem_range.mp hl
  rw [stateDot_eq _ _ _ _ _ _ (by omega) hr hlo hhi,stateDot_eq _ _ _ _ _ _ (by omega) hr hlo hhi]
open Lvm6.FrobK
structure EndF where
  point:List FE2
  forward:Array FE2
  backward:Array FE2
  direct:Array FE2
  value:FE2
def EndF.dec (p:EndF):Boundary :=
  ⟨p.point.map FE2.toE2,⟨p.forward.toList.map FE2.toE2,p.backward.toList.map FE2.toE2,
    p.direct.toList.map FE2.toE2⟩,p.value.toE2⟩
private theorem decSum {ι:Type} (I:Finset ι) (f:ι→FE2) :
    (∑ i∈I,f i).toE2 = ∑ i∈I,(f i).toE2:=map_sum tE f I
theorem physicalLane_dec (r X:List FE2) (s l:ℕ) :
    (physicalLane r s l X).toE2=physicalLane (r.map FE2.toE2) s l (X.map FE2.toE2):=by
  have st (part:StatePart) (b:ℕ):(stateWeight part b r X).toE2 =
      stateWeight part b (r.map FE2.toE2) (X.map FE2.toE2):=by
    unfold stateWeight
    rw [decSum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp only [toE2_eqAtF,toE2_mul',toE2_zero']
  have msg:(messageLane r l X).toE2=messageLane (r.map FE2.toE2) l (X.map FE2.toE2):=by
    simp only [messageLane,decSum,toE2_mul',toE2_eqAtF,List.map_take,List.map_cons,List.map_nil,toE2_getD]
  unfold physicalLane
  split_ifs <;> simp only [toE2_add',st,msg,toE2_zero']
def coeff (U:Array (Array FE2)) (k l:ℕ):FE2:=(U.getD l #[]).getD k 0
theorem coeff_dec (weights:Array FE2) {k l:ℕ} (hk:k<64) (hl:l<25) :
    (coeff (pairedTable weights) k l).toE2 =
      ups (fun z => (weights.toList.map FE2.toE2).getD (64*l+z) 0) k:=by
  rw [coeff,pairedCoefficient _ hl hk,toE2_upsF_getD _ k hk]
  unfold ups upsT
  refine sum_congr rfl fun z hz => ?_
  have hz':=mem_range.mp hz
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hz',Option.map_some,Option.getD_some]
  congr 2
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_map] using toE2_arr_getD weights (64*l+z)
def pointPowers:ℕ→List FE2→List (List FE2)
  | 0,_ => []
  | n+1,p => p :: pointPowers n (p.map squareF)
private theorem powersLength (n:ℕ) (p:List FE2):(pointPowers n p).length=n:=by
  induction n generalizing p <;> simp [pointPowers, *]
theorem powersAt : ∀ (n:ℕ) (p:List FE2) {k:ℕ},k<n →
    (pointPowers n p).getD k []=p.map (frobFE2 k)
  | 0,_,_,h => (by omega)
  | n+1,p,0,_ => by simp [pointPowers,frobFE2]
  | n+1,p,k+1,h => by
    rw [pointPowers,List.getD_cons_succ,powersAt n _ (by omega)]
    simp only [List.map_map]; exact List.map_congr_left fun x _ => by simp [Function.comp_def,squareF_eq,frobFE2]
def singleSide (off:ℕ) (row seg:List FE2) (U:Array (Array FE2)) (k:ℕ) (X:List FE2):FE2 :=
  ∑ m∈range 4,seg.getD m 0 * columnWeight row (m+off) (coeff U k) X
def sideDot (off:ℕ) (row seg lo hi:List FE2) (poly high:Array FE2) (rows:StateRows)
    (U:Array (Array FE2)) (k:ℕ):FE2 :=
  sumRangeFE2 4 fun m => m2B (seg.getD m 0)
    (segmentDot (m+off) row lo hi poly high rows (coeff U k))
theorem sideDot_eq (off:ℕ) (ho:off≤1) (r seg lo hi s:List FE2) (U:Array (Array FE2)) (k:ℕ)
    (hr:r.length=13) (hlo:lo.length=8) (hhi:hi.length=6) :
    sideDot off r seg lo hi s.toArray (eqKernelAFB hi) (pointRows r lo (pushSA s.toArray)) U k =
      dot8 (singleSide off r seg U k) lo hi s:=by
  unfold sideDot singleSide
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left]
  exact sum_congr rfl fun m hm => congrArg (seg.getD m 0 * ·)
    (segmentDot_eq _ (by have:=mem_range.mp hm; omega) _ _ _ _ _ hr hlo hhi)
def segValues (p:List FE2):=(List.range 4).map (eqAtFB ((p.drop 13).take 2))
private theorem segDec (p:List FE2) (k m:ℕ) (hm:m<4) :
    (((segValues p).map (frobFE2 k)).getD m 0).toE2 =
      frobE2 k (eqAtF (((p.map FE2.toE2).drop 13).take 2) m):=by
  simp only [segValues,List.map_map,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hm,Option.map_some,Option.getD_some,Function.comp_apply,
    eqAtFB_eq,toE2_frobFE2,toE2_eqAtF,List.map_take,List.map_drop]
private theorem rowDec (p:List FE2) (k:ℕ) :
    (((p.take 13).map (frobFE2 k)).map FE2.toE2)=(((p.map FE2.toE2).take 13).map (frobE2 k)):=by
  rw [← List.map_take,List.map_map,List.map_map]
  exact List.map_congr_left fun x _ => toE2_frobFE2 k x
theorem singleSide_dec (off:ℕ) (p:List FE2) (weights:Array FE2) {k:ℕ} (hk:k<64) (X:List FE2) :
    (singleSide off ((p.take 13).map (frobFE2 k)) ((segValues p).map (frobFE2 k))
      (pairedTable weights) k X).toE2 =
        physicalSide off (p.map FE2.toE2) (weights.toList.map FE2.toE2) k (X.map FE2.toE2):=by
  unfold singleSide physicalSide columnWeight
  simp only [decSum,toE2_mul',mul_sum]
  refine sum_congr rfl fun m hm => sum_congr rfl fun l hl => ?_
  rw [segDec p k m (mem_range.mp hm),coeff_dec _ hk (mem_range.mp hl),physicalLane_dec,rowDec]
  simp only [laneFactor,mul_assoc]
def endpointFn (p:EndF) (cf:List FE2) (X:List FE2):FE2 :=
  let r:=pointPowers 64 (p.point.take 13)
  let seg:=pointPowers 64 (segValues p.point)
  let A:=pairedTable p.forward
  let B:=pairedTable p.backward
  ∑ k∈range 64,cf.getD k 0 *
    (singleSide 0 (r.getD k []) (seg.getD k []) A k X +
      singleSide 1 (r.getD k []) (seg.getD k []) B k X)
theorem endpointFn_dec (p:EndF) (cf:List FE2) (X:List E2) :
    (endpointFn p cf (X.map FE2.ofE2)).toE2 =
      ∑ k∈range 64,(cf.getD k 0).toE2 * (physicalBundle p.dec).C k X:=by
  unfold endpointFn
  rw [decSum]
  refine sum_congr rfl fun k hk => ?_
  have hk':=mem_range.mp hk
  rw [powersAt _ _ hk',powersAt _ _ hk',toE2_mul',toE2_add',singleSide_dec 0 _ _ hk',
    singleSide_dec 1 _ _ hk',map_toE2_ofE2]
  rfl
def endpointDot (p:EndF) (cf lo hi:List FE2) (s:Array FE2):FE2 :=
  let r:=(pointPowers 64 (p.point.take 13)).toArray
  let seg:=(pointPowers 64 (segValues p.point)).toArray
  let A:=pairedTable p.forward
  let B:=pairedTable p.backward
  let high:=eqKernelAFB hi
  let poly:=pushSA s
  sumRangeFE2 64 fun k =>
    let row:=r.getD k []
    let e:=seg.getD k []
    let rows:=pointRows row lo poly
    m2B (cf.getD k 0) (sideDot 0 row e lo hi s high rows A k +
      sideDot 1 row e lo hi s high rows B k)
theorem endpointDot_eq (p:EndF) (cf lo hi s:List FE2) (hp:p.point.length=16)
    (hlo:lo.length=8) (hhi:hi.length=6) :
    endpointDot p cf lo hi s.toArray=dot8 (endpointFn p cf) lo hi s:=by
  unfold endpointDot endpointFn
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left,dot8_add,
    Array.getD_eq_getD_getElem?,List.getElem?_toArray,← List.getD_eq_getElem?_getD]
  refine sum_congr rfl fun k hk => congrArg (cf.getD k 0 * ·) ?_
  have hk':=mem_range.mp hk
  have hr:((pointPowers 64 (p.point.take 13)).getD k []).length=13:=by
    rw [powersAt _ _ hk']; simp [hp]
  rw [sideDot_eq 0 (by decide) _ _ _ _ _ _ _ hr hlo hhi,
    sideDot_eq 1 (by decide) _ _ _ _ _ _ _ hr hlo hhi]
open Lvm6.PhB Lvm6.Ring Lvm6.ProgB
def mergedClaim (p:EndF) (w:BitClaimF) (mu:FE2) (rl:List (FE2 × FE2)):FClaim :=
  let cf:=cfListF (rl.map Prod.snd)
  ⟨fun X => endpointFn p cf X + ringWFn w.pt (planeCoefsF w.om mu cf) X,
    valFoldF 64 rl (p.value + mu * w.v)⟩
theorem mergedClaim_dec (p:EndF) (w:BitClaimF) (mu:FE2) (rl:List (FE2 × FE2))
    (hrl:rl.length=6) :
    (mergedClaim p w mu rl).dec=frobClaimFour p.dec w.dec mu.toE2
      (rl.map fun pair => (pair.1.toE2,pair.2.toE2)):=by
  let R:=rl.map fun pair => (pair.1.toE2,pair.2.toE2)
  have hr:R.map Prod.snd=(rl.map Prod.snd).map FE2.toE2:=by simp [R,List.map_map,Function.comp_def]
  have hl:(rl.map Prod.snd).length=6:=by simp [hrl]
  have hc:(cfListF (rl.map Prod.snd)).length=64:=by rw [cfListF_length,hl]; rfl
  have hn:(FrobB.merge mu.toE2 (physicalBundle p.dec) (bundleOf w.dec)).n=2 ^ R.length:=by
    simp only [R,List.length_map,hrl]; rfl
  unfold frobClaimFour
  rw [FrobB.halves_claim R _ hn,hr]
  refine Prod.ext (funext fun X => ?_) ?_
  · simp only [FClaim.dec,mergedClaim,toE2_add',endpointFn_dec,toE2_ringWFn,planeCoefsF,
      List.length_zipWith,hc,frobPowsF_length,upsF,upsGoF_length,Nat.min_self]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk':k < 64:=mem_range.mp hk
    have hu:(upsF w.om).length=64:=upsGoF_length tau64L 64 w.om
    have hw:=frobPowsF_length 64 mu
    change _ + FE2.toE2 ((List.zipWith (· * ·) (List.zipWith (· * ·) (cfListF (rl.map Prod.snd)) (frobPowsF 64 mu)) (upsF w.om)).getD k 0) * _=_
    rw [getD_zipWith_mul _ _ k (by rw [List.length_zipWith,hc,hw]; exact hk') (by rw [hu]; exact hk'),
      getD_zipWith_mul _ _ k (by rw [hc]; exact hk') (by rw [hw]; exact hk'),toE2_mul',toE2_mul',
      toE2_cfListF_getD _ k (by rw [hl]; exact hk'),toE2_upsF_getD _ k hk',toE2_frobPowsF_getD _ _ k hk']
    simp only [FrobB.merge,bundleOf,sliceB,BitClaimF.dec,toE2_getD]
    ring
  · simp only [FClaim.dec,mergedClaim,toE2_valFoldF,toE2_add',toE2_mul']
    rfl
def mergedDot (p:EndF) (w:BitClaimF) (mu:FE2) (rl:List (FE2 × FE2))
    (lo hi s:List FE2) (sA:Array FE2):FE2 :=
  let cf:=cfListB (rl.map Prod.snd)
  let planes:=List.zipWith m2B (List.zipWith m2B cf (frobPowsF 64 mu)) (upsFB w.om)
  endpointDot p cf lo hi sA + ringDot8 w.pt planes lo hi s sA
theorem mergedDot_eq (p:EndF) (w:BitClaimF) (mu:FE2) (rl:List (FE2 × FE2))
    (lo hi s:List FE2) (hp:p.point.length=16) (hlo:lo.length=8) (hhi:hi.length=6) :
    mergedDot p w mu rl lo hi s s.toArray=dot8 (mergedClaim p w mu rl).f lo hi s:=by
  unfold mergedDot mergedClaim
  dsimp only
  rw [dot8_add,endpointDot_eq p _ _ _ _ hp hlo hhi,ringDot8_eqG _ _ _ _ _ hlo hhi,ringWF_eq,
    cfListB_eq,planeCoefsF,upsFB_eq,zipWith_m2B]
end Lvm6.KBB.Four.Fast
namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti
open Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open LeanVM.Protocol.Verifier
def BoundaryWord.input (b:BoundaryWord) (offset:ℕ) :=
  b.value + iotaF b.point b.weights.forward offset
theorem inputDec (b:BoundaryWord) (offset:ℕ) :
    (b.input offset).toE2=b.dec.value + segmentIota b.dec.point b.dec.weights.forward offset:=by
  rw [BoundaryWord.input,toE2_add',iotaDec]; rfl
abbrev CoreWord:=BoundaryWord × RideOutF × Six.Fast.AccOutF
def coreDec (o:CoreWord):CoreOut:=(o.1.dec,o.2.1.dec,o.2.2.dec)
def layersF (phi:List FE2→FE2) (s:StartF) (ya yb:FE2):VF CoreWord :=
  VF.bind (firstF s ya yb) fun a =>
  let one:=firstExitF s a
  VF.bind (secondF phi a.point (one.input 2) a.tail.carry a.scale a.lam (a.point ++ a.positions)) fun b =>
  let two:=cycleExitF false one.weights b.1
  VF.bind (thirdF b.1.point (two.input 1) b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1) fun c =>
  let three:=crossExitF two.weights.forward two.weights.backward (fun _ => 1) c.1
  VF.bind (lastF c.1.point (three.input 0) c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
    c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2) fun d =>
  VF.pure (cycleExitF true three.weights d.claim,
    ⟨b.2.1.1,b.2.1.2.1,(b.2.1.2.2 ++ c.2.1) ++ d.wirePoint,d.wireValue⟩,
    ⟨a.lam,(s.point ++ s.mask) ++ a.point,b.2.2.2.2.2.2,d.leafPoint,d.leafValue⟩)
private theorem crossUnit (w:BoundaryWord) (p:PositionF) :
    (crossExitF w.weights.forward w.weights.backward (fun _ => 1) p).dec =
      crossBoundary w.dec.weights.forward w.dec.weights.backward (fun _ => 1) p.dec:=by
  rw [crossExitDec]
  simp only [toE2_one']
  rfl
theorem layersTwin (phi:List E2→E2) (phiF:List FE2→FE2)
    (ht : ∀ p,(phiF p).toE2=phi (p.map FE2.toE2)) (s:StartF) (ya yb:FE2) :
    TwinP (fun o => o.2.1.ry.length=21) coreDec (layers phi s.dec ya.toE2 yb.toE2) (layersF phiF s ya yb):=by
  unfold layers layersF
  refine tw_bindG (firstTwin s ya yb) fun a => ?_
  let one:=firstExitF s a
  have oneDec:one.dec=firstBoundary s.dec a.dec:=firstExitDec s a
  rw [← oneDec]
  have h2:=secondTwin phi phiF ht a.point (one.input 2) a.tail.carry a.scale a.lam (a.point ++ a.positions)
  rw [inputDec,List.map_append] at h2
  refine twP_bind h2 fun b hb => ?_
  let two:=cycleExitF false one.weights b.1
  have twoDec:two.dec=cycleBoundary false one.dec.weights b.1.dec:=cycleExitDec false one.weights b.1
  dsimp only [secondD]
  rw [← twoDec]
  have h3:=thirdTwin b.1.point (two.input 1) b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
  rw [inputDec] at h3
  refine twP_bind h3 fun c hc => ?_
  let three:=crossExitF two.weights.forward two.weights.backward (fun _ => 1) c.1
  have threeDec:three.dec=crossBoundary two.dec.weights.forward two.dec.weights.backward (fun _ => 1) c.1.dec:=crossUnit two c.1
  dsimp only [thirdD]
  rw [← threeDec]
  have h4:=lastTwin c.1.point (three.input 0) c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
    c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
  rw [inputDec,toE2_mul'] at h4
  refine twP_bind h4 fun d hd => twP_pure ?_ ?_
  · simp only [coreDec,LastF.dec,FirstF.dec,RideOutF.dec,Six.Fast.AccOutF.dec,
      cycleExitDec,List.map_append,startPoint,startMask]
    rfl
  · show ((b.2.1.2.2 ++ c.2.1) ++ d.wirePoint).length=21
    simp [hb,hc,hd]
def spongeF (ev:List FE2→FE2) (ya yb:FE2):VF (CoreWord × List FE2) :=
  VF.bind (VF.bind startF fun s => layersF (Six.Fast.phiPermF ev) s ya yb) fun o =>
    VF.bind (fE2Samples gC1 18) fun k => VF.pure (o,k)
def spongeDec (o:CoreWord × List FE2):=(coreDec o.1,o.2.map FE2.toE2)
theorem spongeTwin (Ti:TInst6) (ev:List FE2→FE2) (ht:PhiOk ev Ti.Q Ti.lay) (ya yb:FE2) :
    TwinP (fun o => o.1.2.1.ry.length=21) spongeDec (sponge Ti ya.toE2 yb.toE2) (spongeF ev ya yb):=by
  unfold sponge spongeF caller
  refine twP_bind (tw_bindG startTwin fun s => layersTwin _ _ (Six.Fast.phiPermF_dec ev ht) s ya yb) fun o ho => ?_
  exact tw_bindG (tw_e2Samples gC1 18) fun k => twP_pure rfl ho
abbrev FrontWord:=(CoreWord × List FE2) × OutBF
def frontF (x:Hdr) (y:FE2):VF FrontWord :=
  VF.bind (spongeF phiFast6 (FE2.ofE2 x.accIn.2) y) fun s =>
    VF.bind (Six.Fast.fastTyped base6.Ti phiFast6G x y s.1.2.1) fun t => VF.pure (s,t)
def frontDec (p:FrontWord):FrontOut:=(spongeDec p.1,outBD p.2)
theorem frontTwin (hg:guard6=true) (x:Hdr) (y:FE2) :
    TwinF frontDec (front base6.Ti x y.toE2) (frontF x y):=by
  let hi:=instOkB_dep_fast hg x
  unfold front frontF
  have h:=spongeTwin base6.Ti phiFast6 hi.phi (FE2.ofE2 x.accIn.2) y
  rw [FE2.toE2_ofE2] at h
  exact twP_bind h fun s hs =>
    tw_bind (Six.Fast.typedTwin base6.Ti hi.ok hi.lay phiFast6 hi.phi phiFast6G phiFast6G_eq x y _ hs) fun t => tw_pure rfl
end Lvm6.KBB.Four.Fast
end
