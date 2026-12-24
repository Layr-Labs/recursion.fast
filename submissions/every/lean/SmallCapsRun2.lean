-- New for M-c7i (C7 stage 2, item D): the run facts of the stage-2 extractor program `layeredIR2 descentBody`;
-- copies of `SmallCapsDispatch`, `SmallCapsRunPrelude`, `SmallCapsRunSafety` and `SmallCapsRunBounds` with the parser
-- at `packedBytes2`, the size test `checkFallbackSize2` (268,352), the fronts `compactFront2`/`fallbackFront2`
-- (`packed_front2`, `fallback_front2`, `compact_chain2`, `fallback_chain2`) and the fill `layeredFill2`.
import SmallCapsChainBounds2
import SmallCapsRunBounds

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (packedBytes2 minPackedBytes2 isCompactSize2 nCh2)

/-! ## The dispatch (`SmallCapsDispatch`) -/

theorem parsed_length2 (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR packedBytes2) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]

  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

theorem wf_checkSize2 : WF checkFallbackSize2 := by
  simp +decide [checkFallbackSize2, wCntPs, WF, Prim.dst, rK, rCnt, rT, rPos, rB0, rIsSz, rPosL, rPosL1]

def isCompactWord2 (w : Word) : Word :=
  if ((if w < toWord minPackedBytes2 then (1 : Word) else 0) |||
      (if toWord packedBytes2 < w then (1 : Word) else 0)) = 0 then 1 else 0

private def checkRangePs2 : List Prim :=
  [.const rK (toWord minPackedBytes2), .op .ltu rT rLen rK,
   .const rK (toWord packedBytes2), .op .ltu rK rK rLen,
   .op .or rT rT rK, .const rK 0, .op .eq rIsSz rT rK,
   .const rK (toWord answerFallbackBytes2), .op .eq rK rLen rK,
   .op .or rB0 rIsSz rK]

private def checkAddPs2 : List Prim :=
  [.op .add rPosL rPos rCnt, .op .add rPosL1 rPosL cOne]

private theorem checkRangePs2_sem (M : Mem) (hs : regs ≤ M.size) :
    (runPrims checkRangePs2 M).size = M.size ∧
    rd (runPrims checkRangePs2 M) 0 = rd M 0 ∧
    rd (runPrims checkRangePs2 M) rLen = rd M rLen ∧
    rd (runPrims checkRangePs2 M) rIsSz = isCompactWord2 (rd M rLen) ∧
    rd (runPrims checkRangePs2 M) rB0 =
      isCompactWord2 (rd M rLen) ||| (if rd M rLen = toWord answerFallbackBytes2 then 1 else 0) := by
  simp only [regs] at hs
  simp only [checkRangePs2, runPrims, List.foldl, Prim.run, rLen, rK, rT, rB0, rIsSz]
  refine ⟨by simp only [size_set], ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
       BitVec.ofNat_eq_ofNat, XOp.eval, isCompactWord2]; try rfl)

private theorem checkWCntPs2_sem (M : Mem) (hs : regs ≤ M.size) :
    (runPrims wCntPs M).size = M.size ∧
    rd (runPrims wCntPs M) 0 = rd M 0 ∧
    rd (runPrims wCntPs M) rIsSz = rd M rIsSz ∧
    rd (runPrims wCntPs M) rB0 = rd M rB0 ∧
    rd (runPrims wCntPs M) rCnt = ceil8 (rd M rLen) ∧
    rd (runPrims wCntPs M) rPos = 5 := by
  simp only [regs] at hs
  simp only [wCntPs, runPrims, List.foldl, Prim.run, rLen, rK, rCnt, rT, rPos, rB0, rIsSz]
  refine ⟨by simp only [size_set], ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
       BitVec.ofNat_eq_ofNat, XOp.eval, ceil8]; try rfl)

private theorem checkAddPs2_sem (M : Mem) (hs : regs ≤ M.size) (h1 : rd M 0 = 1) :
    rd (runPrims checkAddPs2 M) rIsSz = rd M rIsSz ∧
    rd (runPrims checkAddPs2 M) rB0 = rd M rB0 ∧
    rd (runPrims checkAddPs2 M) rPosL = rd M rPos + rd M rCnt ∧
    rd (runPrims checkAddPs2 M) rPosL1 = (rd M rPos + rd M rCnt) + 1 := by
  simp only [regs] at hs
  simp only [checkAddPs2, runPrims, List.foldl, Prim.run, cOne, rCnt, rPos, rB0, rIsSz, rPosL, rPosL1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, XOp.eval, h1]; try rfl)

private theorem checkFallbackSize2_split (I : Array Word) (s : St) :
    (semXIR I checkFallbackSize2 s).M =
      runPrims checkAddPs2 (runPrims wCntPs (runPrims checkRangePs2 s.M)) ∧
    (semXIR I checkFallbackSize2 s).o = s.o := by
  simp only [checkFallbackSize2, checkRangePs2, checkAddPs2, semXIR, runPrims, List.foldl_append, and_self]

section CheckSizeSem2
attribute [local irreducible] runPrims semXIR

theorem checkSize_sem2 (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I checkFallbackSize2 s).M rIsSz = isCompactWord2 (rd s.M rLen) ∧
    rd (semXIR I checkFallbackSize2 s).M rB0 =
      isCompactWord2 (rd s.M rLen) ||| (if rd s.M rLen = toWord answerFallbackBytes2 then 1 else 0) ∧
    rd (semXIR I checkFallbackSize2 s).M rPosL = (5 : Word) + ceil8 (rd s.M rLen) ∧
    rd (semXIR I checkFallbackSize2 s).M rPosL1 = ((5 : Word) + ceil8 (rd s.M rLen)) + 1 ∧
    (semXIR I checkFallbackSize2 s).o = s.o := by
  have h1 : rd s.M 0 = 1 := inv.2 0 (by decide)
  have ⟨hsplit, ho⟩ := checkFallbackSize2_split I s
  have ⟨hsz1, h01, hlen1, his1, hb01⟩ := checkRangePs2_sem s.M inv.1
  have hs1 : regs ≤ (runPrims checkRangePs2 s.M).size := by rw [hsz1]; exact inv.1
  have ⟨hsz2, h02, his2, hb02, hcnt2, hpos2⟩ := checkWCntPs2_sem (runPrims checkRangePs2 s.M) hs1
  have hs2 : regs ≤ (runPrims wCntPs (runPrims checkRangePs2 s.M)).size := by rw [hsz2]; exact hs1
  have ⟨his3, hb03, hpl0, hpl1⟩ :=
    checkAddPs2_sem (runPrims wCntPs (runPrims checkRangePs2 s.M)) hs2 (h02.trans (h01.trans h1))
  rw [hsplit, ho, his3, hb03, hpl0, hpl1, his2, hb02, hpos2, hcnt2, hlen1, his1, hb01]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CheckSizeSem2

private theorem isCompactWord2_val {n : Nat} (hn : n < 2^64) :
    isCompactWord2 (toWord n) = if isCompactSize2 n then 1 else 0 := by
  have hlo : (toWord n < toWord minPackedBytes2) ↔ n < minPackedBytes2 := by
    rw [BitVec.lt_def, toNat_toWord hn, toNat_toWord (by decide : minPackedBytes2 < 2^64)]
  have hhi : (toWord packedBytes2 < toWord n) ↔ packedBytes2 < n := by
    rw [BitVec.lt_def, toNat_toWord (by decide : packedBytes2 < 2^64), toNat_toWord hn]
  unfold isCompactWord2
  by_cases a : n < minPackedBytes2 <;> by_cases b : packedBytes2 < n
  · have hc : ¬ isCompactSize2 n := fun ⟨h1, _⟩ => by omega
    rw [if_pos (hlo.mpr a), if_pos (hhi.mpr b), if_neg hc]; decide
  · have hc : ¬ isCompactSize2 n := fun ⟨h1, _⟩ => by omega
    rw [if_pos (hlo.mpr a), if_neg (mt hhi.mp b), if_neg hc]; decide
  · have hc : ¬ isCompactSize2 n := fun ⟨_, h2⟩ => by omega
    rw [if_neg (mt hlo.mp a), if_pos (hhi.mpr b), if_neg hc]; decide
  · have hc : isCompactSize2 n := ⟨by omega, by omega⟩
    rw [if_neg (mt hlo.mp a), if_neg (mt hhi.mp b), if_pos hc]; decide

private theorem posL_words_of_compact {n : Nat} (hc : isCompactSize2 n) :
    (5 : Word) + ceil8 (toWord n) = toWord (posL n) ∧
    ((5 : Word) + ceil8 (toWord n)) + 1 = toWord (posL n + 1) := by
  have hmax : n ≤ 146132 := hc.2
  have hn64 : n < 2^64 := by omega
  have hc8 : (ceil8 (toWord n)).toNat = (n + 7) / 8 := toNat_ceil8 hn64
  have hp0 : (5 : Word) + ceil8 (toWord n) = toWord (posL n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (5 : Word).toNat = 5 from rfl, hc8,
      toNat_toWord (by unfold posL; omega)]
    unfold posL
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hp0, ?_⟩
  rw [hp0]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_toWord (by unfold posL; omega),
    show (1 : Word).toNat = 1 from rfl, toNat_toWord (by unfold posL; omega)]
  unfold posL
  exact Nat.mod_eq_of_lt (by omega)

theorem dispatchSizes2 (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR packedBytes2) s
    let u := semXIR I checkFallbackSize2 t
    (rd u.M rIsSz ≠ 0 ↔ isCompactSize2 π.size) ∧
    (rd u.M rB0 ≠ 0 ↔ isCompactSize2 π.size ∨ π.size = answerFallbackBytes2) ∧
    (isCompactSize2 π.size → rd u.M rPosL = toWord (posL π.size) ∧
      rd u.M rPosL1 = toWord (posL π.size + 1)) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR packedBytes2) s
  have hw : WF (parseIR packedBytes2) :=
    (wf_extIRWith (pz := packedBytes2) (show WF (.blk []) by simp [WF])).1
  have invt : Inv t.M := inv_sem I hw inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have fall : toWord π.size = toWord answerFallbackBytes2 ↔ π.size = answerFallbackBytes2 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : answerFallbackBytes2 < 2^64)] using z
    · intro h; rw [h]
  have ⟨szFlag, b0Flag, p0Eq, p1Eq, _⟩ := checkSize_sem2 I t invt
  rw [szFlag, b0Flag, p0Eq, p1Eq, parsed_length2 I s inv, length, isCompactWord2_val size]
  refine ⟨?_, ?_, fun hc => posL_words_of_compact hc⟩
  · by_cases a : isCompactSize2 π.size <;> simp [a]
  · by_cases a : isCompactSize2 π.size <;> by_cases b : π.size = answerFallbackBytes2
    · simp [if_pos (fall.mpr b), a, b] <;> decide
    · simp [if_neg (fun h => b (fall.mp h)), a, b]
    · simp [if_pos (fall.mpr b), a, b] <;> decide
    · simp [if_neg (fun h => b (fall.mp h)), a, b]

theorem parser_flagS2 (c : Digest) (p : Proof) (L : Log) (hS : isS p = true)
    (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR packedBytes2) s).M rIsK ≠ 0 := by
  have b : p.data.getD 0 0 = sByte := beq_iff_eq.mp hS
  have h0 : p.data[0]? = some sByte := by
    rw [Array.getD_eq_getD_getElem?] at b
    cases h : p.data[0]? with
    | none => rw [h] at b; contradiction
    | some x => rw [h] at b; simpa using b
  have e : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [W.lowByte,getD_toArray,W.tape_byte0 c p L h0]
    rfl
  rw [W.parse_isK _ _ _ inv,if_pos e]
  decide

theorem parser_flagW_or_empty2 (c : Digest) (p : Proof) (L : Log) (hW : isS p = false)
    (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR packedBytes2) s).M rIsK = 0 ∨ p.size = 0 := by
  rcases h : p.data[0]? with _ | b
  · rw [Array.getElem?_eq_none_iff] at h
    exact Or.inr (by change p.data.size = 0; omega)
  · left
    have hne : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF ≠ kindS := by
      intro eq
      have y := congrArg BitVec.toNat eq
      rw [W.lowByte,getD_toArray,W.tape_byte0 c p L h] at y
      have hb : b = sByte := UInt8.toNat_inj.mp y
      have g : p.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?,h]; rfl
      simp [isS,g,hb] at hW
    rw [W.parse_isK _ _ _ inv,if_neg hne]

/-! ## Well-formedness and loop bounds (`SmallCapsRunPrelude`) -/

theorem wf_parseLayered2 : WF (parseIR packedBytes2) :=
  (wf_extIRWith (pz := packedBytes2) (dec := .blk []) (by simp [WF])).1

theorem wf_layeredDec2 : WF (layeredDec2 descentBody) :=
  ⟨⟨wf_compactFront2,
    wf_layeredFront _ _ fallback_front2 _ fallback_chain2 _⟩,wf_cpsIR _,descent_ok.wf,wf_layeredOut⟩

theorem wf_layeredIR2 : WF (layeredIR2 descentBody) :=
  ⟨wf_parseLayered2,⟨wf_checkSize2,⟨wf_layeredDec2,by simp [WF]⟩⟩,
    (wf_extIRWith (pz := packedBytes2) (dec := .blk []) (by simp [WF])).2.2⟩

theorem bounds_layeredDec2 (c : Digest) (p : Proof) (L : Log) (s : St)
    (inv : Inv s.M) (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (packed : rd s.M rIsSz ≠ 0 ↔ isCompactSize2 p.size)
    (kind : isCompactSize2 p.size ∨ p.size = answerFallbackBytes2)
    (hpos : isCompactSize2 p.size → rd s.M rPosL = toWord (posL p.size) ∧
      rd s.M rPosL1 = toWord (posL p.size + 1)) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (layeredDec2 descentBody) s := by
  rw [layeredDec2,boundsOk_seq]
  -- M-hr: `NoLoopT (.seq ..)` through a generic step (the anonymous constructor made the kernel unfold `NoLoopT`).
  have nl : ∀ p q : XIR, NoLoopT p → NoLoopT q → NoLoopT (.seq p q) := fun _ _ hp hq => ⟨hp, hq⟩
  refine ⟨?_,boundsOk_of_noLoopT (show NoLoopT (.seq layeredFill2 (.seq descentBody layeredOut)) from
    nl _ _ (noLoopT_cpsIR _) (nl _ _ descent_ok.noLoopT noLoop_layeredOut)) _⟩
  rw [boundsOk_ite]
  by_cases pSize : isCompactSize2 p.size
  · rw [if_neg (packed.mpr pSize),
      boundsOk_compactFront2_iff _ _ s (posL p.size) inv (hpos pSize).1 (hpos pSize).2,
      compactFront2At]
    have hHigh : p.size ≤ 284368 := by have hmax : p.size ≤ 146132 := pSize.2; omega
    exact bounds_layeredFront c p L s hHigh inv room ht _ packed_front2 _
      (fun t ti ts tr => bounds_compactChain2At c p L pSize hq ht t ti ts tr) _
  · have fSize := kind.resolve_left pSize
    have zero : rd s.M rIsSz = 0 := by by_contra hz; exact pSize (packed.mp hz)
    have low : ShortFrontAligned.logicalFront ≤ p.size := by rw [fSize]; decide
    have program : fallbackChain2 =
        ShortFrontAligned.denseChain (posL p.size) nCh2 chainTable2 sd6 := by
      rw [fallbackChain2, fSize]
    rw [if_pos zero,fallbackFront2,← fSize]
    exact bounds_layeredFront c p L s (by rw [fSize]; decide) inv room ht _ fallback_front2 _
      (fun t ti ts tr => by
        rw [program]
        exact bounds_layeredChain2 c p L low hq ht t (virtualOf_model c p L t low ti ts) tr) _

/-! ## The run's loop bounds (`SmallCapsRunSafety`) -/

section
attribute [local irreducible] BoundsOk semXIR

theorem runBounds2 (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    let inp := extractorInput c p L
    BoundsOk inp.toArray inp.length (layeredIR2 descentBody) (initSt (mem6+mpwX*inp.length)) := by
  obtain ⟨hp,hq,ht⟩ := hdom
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR packedBytes2) s
  let u := semXIR I checkFallbackSize2 v
  have h0 := startInv inp
  have iv : Inv v.M := inv_sem I wf_parseLayered2 h0
  have iu : Inv u.M := inv_sem I wf_checkSize2 iv
  have room : mem6 ≤ u.M.size := by
    simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  have p64 : p.size < 2^64 := by have z := hp; simp only [outCap] at z; omega
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have ⟨pack,flag,hpos⟩ := dispatchSizes2 c p L s h0 p64
  dsimp only
  rw [layeredIR2,boundsOk_seq]
  refine ⟨boundsOk_of_safe (safe_parseIR _ _ _) wf_parseLayered2 _ h0,?_⟩
  change BoundsOk I inp.length (.ite rIsK (.seq checkFallbackSize2 (.ite rB0 (layeredDec2 descentBody) (.blk []))) wIR) v
  rw [boundsOk_ite]
  by_cases kind : rd v.M rIsK = 0
  · rw [if_pos kind]
    exact boundsOk_of_safe (safe_wIR p64 h4 ((Nat.le_trans (Nat.le_add_right _ _) (tape_length c p L)))) wf_wLayered v iv
  · rw [if_neg kind,boundsOk_seq]
    refine ⟨by simp [checkFallbackSize2,BoundsOk],?_⟩
    change BoundsOk I inp.length (.ite rB0 (layeredDec2 descentBody) (.blk [])) u
    rw [boundsOk_ite]
    by_cases sz : rd u.M rB0 = 0
    · rw [if_pos sz]; simp [BoundsOk]
    · rw [if_neg sz]
      exact bounds_layeredDec2 c p L u iu room hq ht pack (flag.mp sz) hpos

end

/-! ## Outputs and halting (`SmallCapsRunBounds`) -/

theorem outsLayeredDec2 (t : Nat) : outs (layeredDec2 descentBody) t ≤ outCap := by
  have p := outs_compactFront2_zero t
  have f := front_outs_zero (posL answerFallbackBytes2) recoverFallback2 fallback_front2 fallbackChain2
    fallback_chain2 capW2 t
  have j : outs layeredFill2 t = 0 := outs_cpsIR t _
  have d := descent_ok.outs t
  have o := (layered_out_bounds t).2
  -- M-hr: an equation instead of `change` (the `change` made the kernel evaluate `outs` on the program).
  have sq : ∀ p q : XIR, outs (.seq p q) t = outs p t + outs q t := fun _ _ => rfl
  have si : ∀ c (p q : XIR), outs (.ite c p q) t = max (outs p t) (outs q t) := fun _ _ _ => rfl
  rw [show outs (layeredDec2 descentBody) t = max (outs compactFront2 t) (outs fallbackFront2 t)+
    (outs layeredFill2 t+(outs descentBody t+outs layeredOut t)) by rw [layeredDec2, sq, si, sq, sq]]
  rw [show outs compactFront2 t = 0 from p,show outs fallbackFront2 t = 0 from f,j,d]
  simp only [max_self,Nat.zero_add]
  exact o.trans (by decide)

section
attribute [local irreducible] semXIR BoundsOk

theorem layered_run_split2 (I : Array Word) (s : St) (D : XIR) :
    let v := semXIR I (parseIR packedBytes2) s
    let u := semXIR I checkFallbackSize2 v
    semXIR I (layeredIR2 D) s =
      if rd v.M rIsK = 0 then semXIR I wIR v
      else if rd u.M rB0 = 0 then u else semXIR I (layeredDec2 D) u :=
  dispatched_sem I s (parseIR packedBytes2) checkFallbackSize2 (layeredDec2 D) wIR

theorem haltsLayered2 (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    ∃ o, (layeredExt2 descentBody).run (extractorInput c p L) (fuel6 (extractorInput c p L).length) = some o ∧
      o.length ≤ outCap := by
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR packedBytes2) s
  let u := semXIR I checkFallbackSize2 v
  have h0 := startInv inp
  have hv : Inv v.M := inv_sem I wf_parseLayered2 h0
  have hu : Inv u.M := inv_sem I wf_checkSize2 hv
  have vo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have uo : u.o = #[] := (checkSize_sem2 I v hv).2.2.2.2.trans vo
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have hp := hdom.1
  have p64 : p.size < 2^64 := by simp only [outCap] at hp; omega
  have hB := runBounds2 c p L hdom
  have hw := run_toProg (P := layeredIR2 descentBody) (input := inp) (f := fuel6 inp.length)
    (show regs ≤ mem6 by decide) wf_layeredIR2 hB (costLayered2 inp.length)
  refine ⟨_,hw,?_⟩
  change (semXIR I (layeredIR2 descentBody) s).o.toList.length ≤ outCap
  rw [layered_run_split2]
  change (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (layeredDec2 descentBody) u).o.toList.length ≤ outCap
  split
  · have c8 : (ceil8 (I.getD 4 0)).toNat = (p.size+7)/8 := by rw [h4,toNat_ceil8 p64]
    rw [wIR_sem I v hv (by rw [c8]; clear * - p64; omega),vo,Array.toList_empty,List.nil_append,
      List.length_map,List.length_range,c8]
    clear * - hp
    omega
  · split
    · rw [uo,Array.toList_empty,List.length_nil]
      exact Nat.zero_le _
    · have branch : BoundsOk I inp.length (layeredDec2 descentBody) u := by
        have room : mem6 ≤ u.M.size := by simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]; omega
        obtain ⟨pack,flag,hpos⟩ := dispatchSizes2 c p L s h0 p64
        exact bounds_layeredDec2 c p L u hu room hdom.2.1 hdom.2.2 pack (flag.mp (by assumption)) hpos
      have b := outs_le (I := I) inp.length (layeredDec2 descentBody) u wf_layeredDec2 hu branch
      rw [uo,Array.size_empty,Nat.zero_add] at b
      rw [Array.length_toList]
      exact b.trans (outsLayeredDec2 inp.length)

end

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.dispatchSizes2
#print axioms Multiproof.SmallCapsX2.runBounds2
#print axioms Multiproof.SmallCapsX2.haltsLayered2
