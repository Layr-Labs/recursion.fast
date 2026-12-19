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
open Multiproof.SmallCaps2 (packedBytes2 nCh2)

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
  simp [checkFallbackSize2, WF, Prim.dst, rK, rB0]

theorem checkSize_sem2 (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I checkFallbackSize2 s).M rB0 =
      rd s.M rIsSz ||| (if rd s.M rLen = toWord answerFallbackBytes2 then 1 else 0) ∧
    rd (semXIR I checkFallbackSize2 s).M rIsSz = rd s.M rIsSz ∧
    (semXIR I checkFallbackSize2 s).o = s.o := by
  have size := inv.1
  simp only [regs] at size
  simp only [checkFallbackSize2, semXIR, runPrims, List.foldl, Prim.run, rLen, rK, rB0, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne, XOp.eval]

  rw [rd_set_self (by omega : 66 < s.M.size)]
  exact ⟨rfl, trivial, trivial⟩

theorem dispatchSizes2 (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR packedBytes2) s
    let u := semXIR I checkFallbackSize2 t
    (rd u.M rIsSz ≠ 0 ↔ π.size = packedBytes2) ∧
    (rd u.M rB0 ≠ 0 ↔ π.size = packedBytes2 ∨ π.size = answerFallbackBytes2) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR packedBytes2) s
  have hw : WF (parseIR packedBytes2) :=
    (wf_extIRWith (pz := packedBytes2) (show WF (.blk []) by simp [WF])).1
  have invt : Inv t.M := inv_sem I hw inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have pack : toWord π.size = toWord packedBytes2 ↔ π.size = packedBytes2 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : packedBytes2 < 2^64)] using z
    · intro h; rw [h]
  have fall : toWord π.size = toWord answerFallbackBytes2 ↔ π.size = answerFallbackBytes2 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : answerFallbackBytes2 < 2^64)] using z
    · intro h; rw [h]
  have base := parse_regs packedBytes2 I s inv
  have ⟨flag,kept,_⟩ := checkSize_sem2 I t invt
  rw [flag,kept,base,parsed_length2 I s inv,length]
  change ((if toWord π.size = toWord packedBytes2 then (1:Word) else 0) ≠ 0 ↔ _) ∧ _
  rw [show BitVec.ofNat 64 packedBytes2 = toWord packedBytes2 from rfl]
  by_cases a : π.size = packedBytes2 <;> by_cases b : π.size = answerFallbackBytes2
  · simp [if_pos (pack.mpr a), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_neg (fun h => b (fall.mp h)), if_pos (pack.mpr a), a,b]
  · simp [if_neg (fun h => a (pack.mp h)), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_neg (fun h => a (pack.mp h)), if_neg (fun h => b (fall.mp h)), a,b]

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
  ⟨⟨wf_layeredFront _ _ packed_front2 _ compact_chain2 _,
    wf_layeredFront _ _ fallback_front2 _ fallback_chain2 _⟩,wf_cpsIR _,descent_ok.wf,wf_layeredOut⟩

theorem wf_layeredIR2 : WF (layeredIR2 descentBody) :=
  ⟨wf_parseLayered2,⟨wf_checkSize2,⟨wf_layeredDec2,by simp [WF]⟩⟩,
    (wf_extIRWith (pz := packedBytes2) (dec := .blk []) (by simp [WF])).2.2⟩

theorem bounds_layeredDec2 (c : Digest) (p : Proof) (L : Log) (s : St)
    (inv : Inv s.M) (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (packed : rd s.M rIsSz ≠ 0 ↔ p.size = packedBytes2)
    (kind : p.size = packedBytes2 ∨ p.size = answerFallbackBytes2) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (layeredDec2 descentBody) s := by
  rw [layeredDec2,boundsOk_seq]
  -- M-hr: `NoLoopT (.seq ..)` through a generic step (the anonymous constructor made the kernel unfold `NoLoopT`).
  have nl : ∀ p q : XIR, NoLoopT p → NoLoopT q → NoLoopT (.seq p q) := fun _ _ hp hq => ⟨hp, hq⟩
  refine ⟨?_,boundsOk_of_noLoopT (show NoLoopT (.seq layeredFill2 (.seq descentBody layeredOut)) from
    nl _ _ (noLoopT_cpsIR _) (nl _ _ descent_ok.noLoopT noLoop_layeredOut)) _⟩
  rw [boundsOk_ite]
  by_cases pSize : p.size = packedBytes2
  · rw [if_neg (packed.mpr pSize),compactFront2,← pSize]
    exact bounds_layeredFront c p L s (by rw [pSize]; decide) inv room ht _ packed_front2 _
      (fun t ti ts tr => bounds_compactChain2 c p L pSize hq ht t ti ts tr) _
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
  have ⟨pack,flag⟩ := dispatchSizes2 c p L s h0 p64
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
      exact bounds_layeredDec2 c p L u iu room hq ht pack (flag.mp sz)

end

/-! ## Outputs and halting (`SmallCapsRunBounds`) -/

theorem outsLayeredDec2 (t : Nat) : outs (layeredDec2 descentBody) t ≤ outCap := by
  have p := front_outs_zero (posL packedBytes2) recoverPacked2 packed_front2 compactChain2 compact_chain2
    compactCapBase2 t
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
  have uo : u.o = #[] := (checkSize_sem2 I v hv).2.2.trans vo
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
        obtain ⟨pack,flag⟩ := dispatchSizes2 c p L s h0 p64
        exact bounds_layeredDec2 c p L u hu room hdom.2.1 hdom.2.2 pack (flag.mp (by assumption))
      have b := outs_le (I := I) inp.length (layeredDec2 descentBody) u wf_layeredDec2 hu branch
      rw [uo,Array.size_empty,Nat.zero_add] at b
      rw [Array.length_toList]
      exact b.trans (outsLayeredDec2 inp.length)

end

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.dispatchSizes2
#print axioms Multiproof.SmallCapsX2.runBounds2
#print axioms Multiproof.SmallCapsX2.haltsLayered2
