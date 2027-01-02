-- Stage 2D (EV-HPQ2 + FROB6): Complete EV10 extractor program (`layeredIR2`, `layeredExt2`),
-- fallback front, IR size (`≤ progCap`), fuel (`≤ fuel6`), bounds, halting, and ready-front descent.
import EVFrontSize
import EVHistFill
import SmallCapsRunBounds
import SmallCapsOutputWitness
import SmallCapsHeaderTape
import SmallCapsSoundBase

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace EVFallbackFront

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2 packedBytes2 minPackedBytes2 isCompactSize2
  expandFrontW2 expandFront2 expandFrontW2_eq Filled2 ckOf2 ckChain2 frontWords2 fillHi2 tailLo2)
open ShortFrontAligned (recoverList denseChain denseBase denseWords logicalFront DenseState DenseTape)
open Multiproof.SmallCapsS2 (Restored restored_size)
open Multiproof.TruncatedMerkle (logicalAnswer)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open Lvm6.Whir.PQ2Iface (GWDcPQ2)
open EvChain (localOffset2 layoutWord2 allowedMsg2 chainCut2 layoutWord2_local)
open EVFullFill EVFullFill.Recovery EVBldWords EVDescent EVHistFill

/-! ## EV10 Fallback Front & Top-Level Extractor Program -/

def fallbackSlots2 : List ((Nat × Nat) × Nat) :=
  (List.range 6851).map fun j => ((8 * layoutWord2 j, 8), j)

def recoverFallback2 : XIR := recoverList fallbackSlots2

def fallbackChain2 : XIR :=
  denseChain (posL answerFallbackBytes2) chainCut2 compactTable2 sd6

def fallbackFront2 : XIR :=
  layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2

def evCheckFallbackSize2 : XIR :=
  .blk ([.const rK (toWord minPackedBytes2), .op .ltu rT rLen rK,
    .const rK (toWord packedBytes2), .op .ltu rK rK rLen,
    .op .or rT rT rK, .const rK 0, .op .eq rIsSz rT rK,
    .const rK (toWord answerFallbackBytes2), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK] ++ wCntPs ++
    [.op .add rPosL rPos rCnt, .op .add rPosL1 rPosL cOne])

def layeredDec2 (D : XIR) : XIR :=
  .seq (.ite rIsSz compactFront2 fallbackFront2) (.seq fillBld (.seq D layeredOut))

def layeredIR2 (D : XIR) : XIR :=
  .seq (parseIR packedBytes2) (.ite rIsK
    (.seq evCheckFallbackSize2 (.ite rB0 (layeredDec2 D) (.blk []))) wIR)

def layeredExt2 (D : XIR) : XProg := toProg mem6 mpwX (layeredIR2 D)

/-! ## Fallback Recovery & Chain Static Bounds -/

theorem layoutWord2_lt (j : Nat) (hj : j < 6851) : layoutWord2 j < 19615 := by
  unfold layoutWord2
  split_ifs <;> omega

theorem fallbackSlots2_fits (size : Nat) (h : denseBase + denseWords ≤ size) :
    ∀ e ∈ fallbackSlots2, ShortFrontAligned.SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ := List.mem_range.mp hj
  have hL := layoutWord2_lt j hJ
  simp only [ShortFrontAligned.SlotFits]
  change 33488896 + 9553 ≤ size at h
  change 5 + 8 * layoutWord2 j / 8 + 1 < 2 ^ 64 ∧ 33488896 + j < 2 ^ 64 ∧ 33488896 + j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallback_front2 : FrontRecover recoverFallback2 :=
  recoverList_front fallbackSlots2 (by simp [fallbackSlots2])
    (fun e he => by
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp he
      have := List.mem_range.mp h
      change j < 9384
      omega)
    fallbackSlots2_fits

theorem fallback_chain2 : FrontChain fallbackChain2 where
  wf := ShortFrontAligned.wf_denseChain (posL answerFallbackBytes2) chainCut2 compactTable2
  noOut := ShortFrontAligned.hasOut_denseChain (posL answerFallbackBytes2) chainCut2 compactTable2
  cost := fun t => (ShortFrontAligned.cost_denseChain_le (posL answerFallbackBytes2) chainCut2 compactTable2 t).trans
    (by have := compactTable2_le; omega)
  size := (ShortFrontAligned.size_denseChain_le (posL answerFallbackBytes2) chainCut2 compactTable2).trans
    (by have := compactTable2_le; omega)

theorem sum_fallback_recovery2 : (fallbackSlots2.map fun x => EVFullFill.Recovery.recoveryCount x.1).sum ≤ 82212 := by
  have h : ∀ xs : List ((Nat × Nat) × Nat),
      (∀ x ∈ xs, EVFullFill.Recovery.recoveryCount x.1 ≤ 12) →
      (xs.map fun x => EVFullFill.Recovery.recoveryCount x.1).sum ≤ 12 * xs.length := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hle
      have h1 := hle x (List.mem_cons_self ..)
      have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h1 := h fallbackSlots2 (fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [EVFullFill.Recovery.recoveryCount])
  rw [show fallbackSlots2.length = 6851 by simp [fallbackSlots2]] at h1
  omega

theorem size_fallbackReads (pos : Nat) : sizeIR (layeredReads pos capW2) = 12905 := by
  simp only [layeredReads, sizeIR_seq, sizeIR_read6IR]
  rfl

theorem size_fallbackChain2 : sizeIR fallbackChain2 ≤ 44868 := by
  have a := ShortFrontAligned.size_denseChain_le (posL answerFallbackBytes2) chainCut2 compactTable2
  rw [compactTable_words] at a
  unfold fallbackChain2
  omega

theorem fallbackFront2_eq : fallbackFront2 = layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2 := rfl
theorem recoverFallback2_eq : recoverFallback2 = ShortFrontAligned.recoverList fallbackSlots2 := rfl
theorem fallbackChain2_eq : fallbackChain2 = ShortFrontAligned.denseChain (posL answerFallbackBytes2) chainCut2 compactTable2 sd6 := rfl
theorem layeredDec2_eq (D : XIR) : layeredDec2 D = .seq (.ite rIsSz compactFront2 fallbackFront2) (.seq fillBld (.seq D layeredOut)) := rfl
theorem layeredIR2_eq (D : XIR) : layeredIR2 D = .seq (parseIR packedBytes2) (.ite rIsK (.seq evCheckFallbackSize2 (.ite rB0 (layeredDec2 D) (.blk []))) wIR) := rfl

attribute [local irreducible] toProg compactTable2 fallbackSlots2 recoverFallback2 fallbackChain2 fallbackFront2 compactFront2 fillBld descentBody2 layeredOut layeredDec2 layeredIR2

theorem parse2_size : sizeIR (parseIR packedBytes2) ≤ 40 := by decide
theorem check2_size : sizeIR evCheckFallbackSize2 ≤ 40 := by decide
theorem wIR_size : sizeIR wIR ≤ 40 := by decide

private theorem assembly_size_ev (p q f d o w parse check : XIR)
    (hp : sizeIR p ≤ 205521) (hq : sizeIR q ≤ 140289)
    (hf : sizeIR f ≤ 14078) (hd : sizeIR d ≤ 523570) (ho : sizeIR o ≤ 145000)
    (hw : sizeIR w ≤ 40) (hparse : sizeIR parse ≤ 40) (hc : sizeIR check ≤ 40) :
    7 + sizeIR (.seq parse (.ite rIsK
      (.seq check (.ite rB0 (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) + 1 ≤ progCap := by
  have emp : sizeIR (.blk []) = 1 := rfl
  simp only [sizeIR_seq, EVFullFill.Recovery.size_branch, emp, progCap]
  omega

private theorem front_size_ev (pos : Nat) (R C : XIR) (cap : Nat → Nat)
    (hR : sizeIR R ≤ 82213) (hC : sizeIR C ≤ 44868) (hRd : sizeIR (layeredReads pos cap) = 12905) :
    sizeIR (layeredFront pos R C cap) ≤ 140289 := by
  have ix := EVFullFill.Recovery.size_idx pos
  have z : sizeIR resetDense = 5 := by unfold sizeIR resetDense; rfl
  unfold layeredFront
  simp only [sizeIR_seq, ix, hRd, z]
  omega

section SizeBounds
attribute [local irreducible] sizeIR

theorem fallbackFront2_size : sizeIR fallbackFront2 ≤ 140289 := by
  have s : sizeIR recoverFallback2 ≤ 82213 := by
    rw [recoverFallback2_eq, EVFullFill.Recovery.size_recover fallbackSlots2]
    have b := sum_fallback_recovery2
    omega
  rw [fallbackFront2_eq]
  exact front_size_ev (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2
    s size_fallbackChain2 (size_fallbackReads (posL answerFallbackBytes2))

theorem layeredIR2_size : 7 + sizeIR (layeredIR2 descentBody2) + 1 ≤ progCap := by
  rw [layeredIR2_eq, layeredDec2_eq]
  exact assembly_size_ev compactFront2 fallbackFront2 fillBld descentBody2 layeredOut wIR
    (parseIR packedBytes2) evCheckFallbackSize2
    size_front_reg fallbackFront2_size (le_of_eq (fillBudget 0).1) sizeIR_descentBody2
    size_layeredOut wIR_size parse2_size check2_size

end SizeBounds

theorem layeredExt2_size : (layeredExt2 descentBody2).body.size ≤ progCap := by
  unfold layeredExt2
  rw [body_size_toProg]
  exact layeredIR2_size

private theorem parse2_cost (t : Nat) : cost (parseIR packedBytes2) t ≤ 40 := by
  simp [parseIR, readAt, kindPs, cost, blkSteps]
private theorem check2_cost (t : Nat) : cost evCheckFallbackSize2 t ≤ 40 := by
  simp [evCheckFallbackSize2, wCntPs, cost, blkSteps]
private theorem wIR_cost (t : Nat) : cost wIR t ≤ 30 + 8 * t := by
  simp [wIR, wPre, wBody, wCntPs, readAt, cost, blkSteps, Aff.eval]; omega
private theorem fallbackReads_cost (t : Nat) : cost (layeredReads (posL answerFallbackBytes2) capW2) t = 166513999916 := by
  simp only [layeredReads, cost, cost_read6IR]; norm_num [readCost6]
private theorem fallbackSlots2_len : fallbackSlots2.length = 6851 := by
  unfold fallbackSlots2; simp

private theorem boundedAssembly_ev (p q f d o parse check w : XIR) (t : Nat)
    (hp : cost p t ≤ 450000000000 + 2700 * t) (hq : cost q t ≤ 450000000000 + 2700 * t)
    (hf : cost f t ≤ 21069) (hd : cost d t ≤ 66000000000000) (ho : cost o t ≤ 25000000)
    (hparse : cost parse t ≤ 40) (hc : cost check t ≤ 40) (hw : cost w t ≤ 30 + 8 * t) :
    mem6 + mpwX * t + cost (.seq parse (.ite rIsK (.seq check (.ite rB0
      (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) t + 8 ≤ fuel6 t := by
  have front : max (cost p t) (cost q t) ≤ 450000000000 + 2700 * t := max_le hp hq
  have emp : cost (.blk []) t = 1 := rfl
  simp only [cost_seq_eq, cost_ite_eq, emp]
  have next : max ((max (cost p t) (cost q t) + 1) +
      (cost f t + (cost d t + cost o t + 1) + 1) + 1) 1 ≤ 67000000000000 + 2700 * t := by
    apply max_le <;> omega
  have total : max (cost check t +
      (max ((max (cost p t) (cost q t) + 1) +
        (cost f t + (cost d t + cost o t + 1) + 1) + 1) 1 + 1) + 1) (cost w t) ≤
      67000000000050 + 2700 * t := by
    apply max_le <;> omega
  simp only [mem6, mpwX, fuel6]
  norm_num
  omega

private theorem front_cost_ev (pos : Nat) (R C : XIR) (cap : Nat → Nat) (t : Nat)
    (hR : cost R t ≤ 41 * 6851 + 1)
    (hC : cost C t ≤ 216 + 9 * 4484 + 240 * t)
    (hRd : cost (layeredReads pos cap) t = 166513999916) :
    cost (layeredFront pos R C cap) t ≤ 450000000000 + 2700 * t := by
  have hz : cost resetDense t = 5 := rfl
  unfold layeredFront
  simp only [cost_seq_eq, hz, hRd, cost_idxIR4]
  omega

section CostBounds
attribute [local irreducible] cost

theorem fallbackFront2_cost (t : Nat) : cost fallbackFront2 t ≤ 450000000000 + 2700 * t := by
  have hrec : cost recoverFallback2 t ≤ 41 * 6851 + 1 := by
    rw [recoverFallback2_eq]
    have a := ShortFrontAligned.prefix_fold_cost fallbackSlots2 t
    rw [fallbackSlots2_len] at a
    exact a
  have hc := fallback_chain2.cost t
  rw [chainTable_length_le] at hc
  rw [fallbackFront2_eq]
  exact front_cost_ev (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2 t
    hrec hc (fallbackReads_cost t)

theorem costLayered2 (t : Nat) : mem6 + mpwX * t + cost (layeredIR2 descentBody2) t + 8 ≤ fuel6 t := by
  rw [layeredIR2_eq, layeredDec2_eq]
  exact boundedAssembly_ev compactFront2 fallbackFront2 fillBld descentBody2 layeredOut
    (parseIR packedBytes2) evCheckFallbackSize2 wIR t
    (compactFront2_cost t) (fallbackFront2_cost t) (le_of_eq (fillBudget t).2)
    (cost_descentBody2 t) (layered_out_bounds t).1 (parse2_cost t) (check2_cost t) (wIR_cost t)

end CostBounds

/-! ## Dispatch, Well-Formedness, Loop Bounds, and Halting -/

theorem parsed_length2 (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR packedBytes2) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

theorem wf_checkSize2 : WF evCheckFallbackSize2 := by
  simp +decide [evCheckFallbackSize2, wCntPs, WF, Prim.dst, rK, rCnt, rT, rPos, rB0, rIsSz, rPosL, rPosL1]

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
       BitVec.ofNat_eq_ofNat, XOp.eval, ceil8])

private theorem checkAddPs2_sem (M : Mem) (hs : regs ≤ M.size) (h1 : rd M 0 = 1) :
    rd (runPrims checkAddPs2 M) rIsSz = rd M rIsSz ∧
    rd (runPrims checkAddPs2 M) rB0 = rd M rB0 ∧
    rd (runPrims checkAddPs2 M) rPosL = rd M rPos + rd M rCnt ∧
    rd (runPrims checkAddPs2 M) rPosL1 = (rd M rPos + rd M rCnt) + 1 := by
  simp only [regs] at hs
  simp only [checkAddPs2, runPrims, List.foldl, Prim.run, cOne, rCnt, rPos, rB0, rIsSz, rPosL, rPosL1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, XOp.eval, h1])

private theorem checkFallbackSize2_split (I : Array Word) (s : St) :
    (semXIR I evCheckFallbackSize2 s).M =
      runPrims checkAddPs2 (runPrims wCntPs (runPrims checkRangePs2 s.M)) ∧
    (semXIR I evCheckFallbackSize2 s).o = s.o := by
  simp only [evCheckFallbackSize2, checkRangePs2, checkAddPs2, semXIR, runPrims, List.foldl_append, and_self]

section CheckSizeSem2
attribute [local irreducible] runPrims semXIR

theorem checkSize_sem2 (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I evCheckFallbackSize2 s).M rIsSz = isCompactWord2 (rd s.M rLen) ∧
    rd (semXIR I evCheckFallbackSize2 s).M rB0 =
      isCompactWord2 (rd s.M rLen) ||| (if rd s.M rLen = toWord answerFallbackBytes2 then 1 else 0) ∧
    rd (semXIR I evCheckFallbackSize2 s).M rPosL = (5 : Word) + ceil8 (rd s.M rLen) ∧
    rd (semXIR I evCheckFallbackSize2 s).M rPosL1 = ((5 : Word) + ceil8 (rd s.M rLen)) + 1 ∧
    (semXIR I evCheckFallbackSize2 s).o = s.o := by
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

private theorem isCompactWord2_val {n : Nat} (hn : n < 2 ^ 64) :
    isCompactWord2 (toWord n) = if isCompactSize2 n then 1 else 0 := by
  have hlo : (toWord n < toWord minPackedBytes2) ↔ n < minPackedBytes2 := by
    rw [BitVec.lt_def, toNat_toWord hn, toNat_toWord (by decide : minPackedBytes2 < 2 ^ 64)]
  have hhi : (toWord packedBytes2 < toWord n) ↔ packedBytes2 < n := by
    rw [BitVec.lt_def, toNat_toWord (by decide : packedBytes2 < 2 ^ 64), toNat_toWord hn]
  unfold isCompactWord2
  by_cases a : n < minPackedBytes2 <;> by_cases b : packedBytes2 < n
  · have hc : ¬ isCompactSize2 n := fun ⟨h1, _⟩ => by omega
    rw [ite_eq_left (hlo.mpr a), ite_eq_left (hhi.mpr b), ite_eq_right hc]; decide
  · have hc : ¬ isCompactSize2 n := fun ⟨h1, _⟩ => by omega
    rw [ite_eq_left (hlo.mpr a), ite_eq_right (mt hhi.mp b), ite_eq_right hc]; decide
  · have hc : ¬ isCompactSize2 n := fun ⟨_, h2⟩ => by omega
    rw [ite_eq_right (mt hlo.mp a), ite_eq_left (hhi.mpr b), ite_eq_right hc]; decide
  · have hc : isCompactSize2 n := ⟨by omega, by omega⟩
    rw [ite_eq_right (mt hlo.mp a), ite_eq_right (mt hhi.mp b), ite_eq_left hc]; decide

private theorem posL_words_of_compact {n : Nat} (hc : isCompactSize2 n) :
    (5 : Word) + ceil8 (toWord n) = toWord (posL n) ∧
    ((5 : Word) + ceil8 (toWord n)) + 1 = toWord (posL n + 1) := by
  have hmax : n ≤ 132940 := hc.2
  have hn64 : n < 2 ^ 64 := by omega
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

theorem dispatchSizes2 (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2 ^ 64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR packedBytes2) s
    let u := semXIR I evCheckFallbackSize2 t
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
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have fall : toWord π.size = toWord answerFallbackBytes2 ↔ π.size = answerFallbackBytes2 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : answerFallbackBytes2 < 2 ^ 64)] using z
    · intro h; rw [h]
  have ⟨szFlag, b0Flag, p0Eq, p1Eq, _⟩ := checkSize_sem2 I t invt
  rw [szFlag, b0Flag, p0Eq, p1Eq, parsed_length2 I s inv, length, isCompactWord2_val size]
  refine ⟨?_, ?_, fun hc => posL_words_of_compact hc⟩
  · by_cases a : isCompactSize2 π.size <;> simp [a]
  · by_cases a : isCompactSize2 π.size <;> by_cases b : π.size = answerFallbackBytes2
    · simp [a, b]
    · simp [ite_eq_right (fun h => b (fall.mp h)), a, b]
    · simp [a, b]
    · simp [ite_eq_right (fun h => b (fall.mp h)), a, b]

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
    rw [W.lowByte, getD_toArray, W.tape_byte0 c p L h0]
    rfl
  rw [W.parse_isK _ _ _ inv, ite_eq_left e]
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
      rw [W.lowByte, getD_toArray, W.tape_byte0 c p L h] at y
      have hb : b = sByte := UInt8.toNat_inj.mp y
      have g : p.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
      simp [isS, g, hb] at hW
    rw [W.parse_isK _ _ _ inv, ite_eq_right hne]

theorem wf_parseLayered2 : WF (parseIR packedBytes2) :=
  (wf_extIRWith (pz := packedBytes2) (dec := .blk []) (by simp [WF])).1

theorem wf_fallbackFront2 : WF fallbackFront2 := by
  rw [fallbackFront2_eq]
  exact EVFullFill.Recovery.wf_layeredFront _ _ fallback_front2 _ fallback_chain2 _

theorem wf_layeredDec2 : WF (layeredDec2 descentBody2) := by
  rw [layeredDec2_eq]; exact ⟨⟨wf_compactFront2, wf_fallbackFront2⟩, fillWell.1, wf_descentBody2, wf_layeredOut⟩

theorem wf_layeredIR2 : WF (layeredIR2 descentBody2) := by
  rw [layeredIR2_eq]; exact ⟨wf_parseLayered2, ⟨wf_checkSize2, ⟨wf_layeredDec2, by simp [WF]⟩⟩,
    (wf_extIRWith (pz := packedBytes2) (dec := .blk []) (by simp [WF])).2.2⟩

private theorem noLoop_denseWord (n : Nat) : NoLoopT (ShortFrontAligned.denseWord n) := by
  simp [ShortFrontAligned.denseWord, ShortFrontAligned.denseQuery, lenIR, ansIR, lastIR, recIR,
    recPre, st4IR, nextIR, nextPre, stNext, NoLoopT, ShortFrontAligned.noLoop_denseInput]

private theorem noLoop_denseReadAt (d pos : Nat) : NoLoopT (ShortFrontAligned.denseReadAt d pos) :=
  ⟨trivial, ShortFrontAligned.noLoop_denseInput ..⟩

private theorem noLoop_denseCntBody : NoLoopT ShortFrontAligned.denseCntBody :=
  ⟨ShortFrontAligned.noLoop_denseInput .., trivial⟩

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) :
    BoundsOk I t (.loopT c n cap p) s :=
  ⟨loopBound.1, fun _ _ => boundsOk_of_noLoopT h _⟩

theorem bounds_fallbackChain2 (c : Digest) (p : Proof) (L : Log) (hs : logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (denseChain (posL p.size) chainCut2 compactTable2 sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by
    rw [show v.size = p.size from virtualOf_size s hs]
    rfl
  have top : (extractorInput c v L).length ≤ 2 ^ 64 := vt.trans_le ht
  have wf : WF (chainIR pos chainCut2 compactTable2 sd6) :=
    wf_chainIR pos chainCut2 compactTable2 wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top chainCut2 compactTable2 (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let last : XIR := .blk [.const rKd (toWord (pos + 1)), .op .sub rCn5 rP rKd]
  let tail : XIR := .seq (storesIR chB compactTable2) (.seq sd6 (.blk (startPs pos)))
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, ShortFrontAligned.separate, rP, regs,
      ShortFrontAligned.rDensePos, ShortFrontAligned.rDenseTmp, ShortFrontAligned.rDenseAux])
  have eqStart :
      semXIR I (.seq start (ShortFrontAligned.denseReadAt rN pos)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    rw [semXIR_seq, semXIR_seq, ShortFrontAligned.sem_other_tape I J start trivial]
    exact ShortFrontAligned.denseReadAt_exact I J _ _ _ startState (by unfold ShortFrontAligned.separate; decide)
  have eqPre :
      semXIR I (.seq (ShortFrontAligned.denseCnt pos) tail) s = semXIR J (.seq (cntIR pos) tail) s := by
    have nt : ShortFrontAligned.noTape tail := ⟨ShortFrontAligned.noTape_stores chB compactTable2, ⟨trivial, trivial⟩, trivial⟩
    calc
      _ = semXIR I tail (semXIR I (ShortFrontAligned.denseCnt pos) s) := semXIR_seq ..
      _ = semXIR I tail (semXIR J (cntIR pos) s) :=
        congrArg (semXIR I tail) (ShortFrontAligned.denseCnt_model I J s pos h size).1
      _ = semXIR J tail (semXIR J (cntIR pos) s) := congrFun (ShortFrontAligned.sem_other_tape I J tail nt) _
      _ = _ := (semXIR_seq ..).symm
  change BoundsOk J t (.seq (.seq (cntIR pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR chainCut2))) s at ref
  change BoundsOk I t (.seq (.seq (ShortFrontAligned.denseCnt pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord chainCut2))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT
    (show NoLoopT tail from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, trivial⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq start (ShortFrontAligned.denseReadAt rN pos))
      (.loopT rCW rN ⟨0, 1, 5⟩ ShortFrontAligned.denseCntBody)) last) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT (show NoLoopT (.seq start (ShortFrontAligned.denseReadAt rN pos)) from
    ⟨trivial, noLoop_denseReadAt ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, trivial⟩

section BoundsAndHalting
attribute [local irreducible] semXIR BoundsOk

theorem bounds_layeredDec2 (c : Digest) (p : Proof) (L : Log) (s : St)
    (inv : Inv s.M) (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (packed : rd s.M rIsSz ≠ 0 ↔ isCompactSize2 p.size)
    (kind : isCompactSize2 p.size ∨ p.size = answerFallbackBytes2)
    (hpos : isCompactSize2 p.size → rd s.M rPosL = toWord (posL p.size) ∧
      rd s.M rPosL1 = toWord (posL p.size + 1)) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (layeredDec2 descentBody2) s := by
  rw [layeredDec2_eq, boundsOk_seq]
  have nl : ∀ p q : XIR, NoLoopT p → NoLoopT q → NoLoopT (.seq p q) := fun _ _ hp hq => ⟨hp, hq⟩
  refine ⟨?_, boundsOk_of_noLoopT (show NoLoopT (.seq fillBld (.seq descentBody2 layeredOut)) from
    nl _ _ fillWell.2.1 (nl _ _ noLoopT_descentBody2 noLoop_layeredOut)) _⟩
  rw [boundsOk_ite]
  by_cases pSize : isCompactSize2 p.size
  · rw [ite_eq_right (packed.mpr pSize),
      boundsOk_compactFront2_iff _ _ s (posL p.size) inv (hpos pSize).1 (hpos pSize).2,
      compactFront2At]
    have hHigh : p.size ≤ 284368 := by have hmax : p.size ≤ 132940 := pSize.2; omega
    exact bounds_layeredFront c p L s hHigh inv room ht _ packed_front2 _
      (fun t ti ts tr => bounds_compactChain2At c p L pSize hq ht t ti ts tr) _
  · have fSize := kind.resolve_left pSize
    have zero : rd s.M rIsSz = 0 := by by_contra hz; exact pSize (packed.mp hz)
    have low : logicalFront ≤ p.size := by rw [fSize]; decide
    have program : fallbackChain2 = denseChain (posL p.size) chainCut2 compactTable2 sd6 := by
      rw [fallbackChain2_eq, fSize]
    have eF : fallbackFront2 = layeredFront (posL p.size) recoverFallback2 fallbackChain2 capW2 := by
      rw [fallbackFront2_eq, fSize]
    rw [ite_eq_left zero, eF]
    exact bounds_layeredFront c p L s (by rw [fSize]; decide) inv room ht _ fallback_front2 _
      (fun t ti ts tr => by
        rw [program]
        exact bounds_fallbackChain2 c p L low hq ht t (virtualOf_model c p L t low ti ts) tr) _

theorem runBounds2 (c : Digest) (p : Proof) (L : Log) (h : W.InDomW c p L) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (layeredIR2 descentBody2) (initSt (mem6 + mpwX * (extractorInput c p L).length)) := by
  obtain ⟨hp, hq, ht⟩ := h
  have p64 : p.size < 2 ^ 64 := by simp only [outCap] at hp; omega
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6 + mpwX * inp.length)
  let t := semXIR I (parseIR packedBytes2) s
  let u := semXIR I evCheckFallbackSize2 t
  have i0 : Inv s.M := startInv inp
  have it : Inv t.M := inv_sem I wf_parseLayered2 i0
  have iu : Inv u.M := inv_sem I wf_checkSize2 it
  have room : mem6 ≤ u.M.size := by
    simp only [u, t, s, size_sem, initSt_M, size_runPrims, Array.size_replicate]; omega
  obtain ⟨pack, flag, hpos⟩ := dispatchSizes2 c p L s i0 p64
  rw [layeredIR2_eq, boundsOk_seq]
  refine ⟨boundsOk_of_noLoopT (by simp [parseIR, readAt, kindPs, NoLoopT]) _, ?_⟩
  change BoundsOk I inp.length (.ite rIsK (.seq evCheckFallbackSize2
    (.ite rB0 (layeredDec2 descentBody2) (.blk []))) wIR) t
  rw [boundsOk_ite]
  by_cases z : rd t.M rIsK = 0
  · rw [ite_eq_left z]
    have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray, tape_getD4]
    exact boundsOk_of_safe (safe_wIR p64 h4 (Nat.le_trans (Nat.le_add_right _ _) (tape_length c p L)))
      wf_wLayered t it
  · rw [ite_eq_right z, boundsOk_seq]
    refine ⟨by simp [evCheckFallbackSize2, BoundsOk], ?_⟩
    change BoundsOk I inp.length (.ite rB0 (layeredDec2 descentBody2) (.blk [])) u
    rw [boundsOk_ite]
    by_cases sz : rd u.M rB0 = 0
    · rw [ite_eq_left sz]; simp [BoundsOk]
    · rw [ite_eq_right sz]
      exact bounds_layeredDec2 c p L u iu room hq ht pack (flag.mp sz) hpos

theorem outsLayeredDec2 (t : Nat) : outs (layeredDec2 descentBody2) t ≤ outCap := by
  have p := outs_compactFront2_zero t
  have f : outs fallbackFront2 t = 0 := by
    have e : fallbackFront2 = layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2 := by
      exact fallbackFront2_eq
    rw [e]
    exact front_outs_zero (posL answerFallbackBytes2) recoverFallback2 fallback_front2 fallbackChain2
      fallback_chain2 capW2 t
  have j : outs fillBld t = 0 := fillOut t
  have d : outs descentBody2 t = 0 := outs_descentBody2 t
  have o := (layered_out_bounds t).2
  have sq : ∀ p q : XIR, outs (.seq p q) t = outs p t + outs q t := fun _ _ => rfl
  have si : ∀ c (p q : XIR), outs (.ite c p q) t = max (outs p t) (outs q t) := fun _ _ _ => rfl
  rw [show outs (layeredDec2 descentBody2) t = max (outs compactFront2 t) (outs fallbackFront2 t) +
    (outs fillBld t + (outs descentBody2 t + outs layeredOut t)) by rw [layeredDec2_eq, sq, si, sq, sq]]
  rw [p, f, j, d]
  simp only [max_self, Nat.zero_add]
  exact o.trans (by decide)

theorem layered_run_split2 (I : Array Word) (s : St) (D : XIR) :
    let v := semXIR I (parseIR packedBytes2) s
    let u := semXIR I evCheckFallbackSize2 v
    semXIR I (layeredIR2 D) s =
      if rd v.M rIsK = 0 then semXIR I wIR v
      else if rd u.M rB0 = 0 then u else semXIR I (layeredDec2 D) u :=
  by rw [layeredIR2_eq]; exact dispatched_sem I s (parseIR packedBytes2) evCheckFallbackSize2 (layeredDec2 D) wIR

theorem haltsLayered2 (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    ∃ o, (layeredExt2 descentBody2).run (extractorInput c p L) (fuel6 (extractorInput c p L).length) = some o ∧
      o.length ≤ outCap := by
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6 + mpwX * inp.length)
  let v := semXIR I (parseIR packedBytes2) s
  let u := semXIR I evCheckFallbackSize2 v
  have h0 := startInv inp
  have hv : Inv v.M := inv_sem I wf_parseLayered2 h0
  have hu : Inv u.M := inv_sem I wf_checkSize2 hv
  have vo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have uo : u.o = #[] := (checkSize_sem2 I v hv).2.2.2.2.trans vo
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray, tape_getD4]
  have hp := hdom.1
  have p64 : p.size < 2 ^ 64 := by simp only [outCap] at hp; omega
  have hB := runBounds2 c p L hdom
  have hw := run_toProg (P := layeredIR2 descentBody2) (input := inp) (f := fuel6 inp.length)
    (show regs ≤ mem6 by decide) wf_layeredIR2 hB (costLayered2 inp.length)
  refine ⟨_, hw, ?_⟩
  change (semXIR I (layeredIR2 descentBody2) s).o.toList.length ≤ outCap
  rw [layered_run_split2]
  change (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (layeredDec2 descentBody2) u).o.toList.length ≤ outCap
  split
  · have c8 : (ceil8 (I.getD 4 0)).toNat = (p.size + 7) / 8 := by rw [h4, toNat_ceil8 p64]
    rw [wIR_sem I v hv (by rw [c8]; clear * - p64; omega), vo, Array.toList_empty, List.nil_append,
      List.length_map, List.length_range, c8]
    clear * - hp
    omega
  · split
    · rw [uo, Array.toList_empty, List.length_nil]
      exact Nat.zero_le _
    · have branch : BoundsOk I inp.length (layeredDec2 descentBody2) u := by
        have room : mem6 ≤ u.M.size := by
          simp only [u, v, s, size_sem, initSt_M, size_runPrims, Array.size_replicate]; omega
        obtain ⟨pack, flag, hpos⟩ := dispatchSizes2 c p L s h0 p64
        exact bounds_layeredDec2 c p L u hu room hdom.2.1 hdom.2.2 pack (flag.mp (by assumption)) hpos
      have b := outs_le (I := I) inp.length (layeredDec2 descentBody2) u wf_layeredDec2 hu branch
      rw [uo, Array.size_empty, Nat.zero_add] at b
      rw [Array.length_toList]
      exact b.trans (outsLayeredDec2 inp.length)

end BoundsAndHalting

/-! ## Fallback Front Semantics & Unified Front-to-Descent Bridge -/

theorem fallbackSlots2_unique : (fallbackSlots2.map Prod.snd).Nodup := by
  unfold fallbackSlots2; simpa [List.map_map, Function.comp_def] using List.nodup_range (n := 6851)

theorem fallbackSlot2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} (hj : j < 6851) :
    rd (semXIR I recoverFallback2 s).M (denseBase + j) = I.getD (5 + layoutWord2 j) 0 := by
  have included : ((8 * layoutWord2 j, 8), j) ∈ fallbackSlots2 := by
    unfold fallbackSlots2; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rw [recoverFallback2_eq,
    ShortFrontAligned.recoverList_hit I fallbackSlots2 s inv
      (fallbackSlots2_fits _ room) fallbackSlots2_unique _ included]
  simpa [ShortFrontAligned.restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5 + layoutWord2 j) 0)

theorem recoveredFallback_raw2 (c : Digest) (p : Proof) (L : Log) (s : St)
    (hs : p.size = answerFallbackBytes2) (inv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 6851) :
    rd (semXIR (extractorInput c p L).toArray recoverFallback2 s).M (denseBase + j) =
      (packBytes (p.extract 0 rawBytes2).data.toList).getD (layoutWord2 j) 0 := by
  have hi := layoutWord2_lt j hj
  have hRaw : (p.extract 0 rawBytes2).size = rawBytes2 := by
    rw [ByteArray.size_extract, hs]
    decide
  have hfb : p.size = 268312 := hs
  rw [fallbackSlot2 _ s inv room hj, getD_toArray, tape_getD_proof c p L (by omega),
    ← List.getD_eq_getElem _ 0, alignedWord p (by omega), alignedWord (p.extract 0 rawBytes2)]
  · rw [ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rw [Nat.min_eq_left]
    change _ ≤ 156920
    omega
  · rw [hRaw]
    change _ ≤ 156920
    omega

theorem fallbackCapWords2 (c : Digest) (p : Proof) (L : Log) (hs : p.size = answerFallbackBytes2)
    {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (extractorInput c p L).toArray.getD (capW2 i + k) 0 =
      (extractorInput c (p.extract 0 rawBytes2) L).toArray.getD (capW2 i + k) 0 := by
  have ⟨r0, _, rfit, _, _⟩ := capGeometry2 hi
  let w := capW2 i - 5 + k
  have len : 8 * w + 8 ≤ rawBytes2 := by
    change _ ≤ 156920
    unfold w
    omega
  have ht : (p.extract 0 rawBytes2).size = rawBytes2 := by
    rw [ByteArray.size_extract, hs]
    decide
  have es (q : Proof) (hw : 8 * w + 8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5 + w) 0 =
        toWord (ofLE (q.extract (8 * w) (8 * w + 8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show capW2 i + k = 5 + w by unfold w; omega, es p (by rw [hs]; exact len.trans (by decide)),
    es _ (ht.symm ▸ len), ByteArray.extract_extract]
  simp only [Nat.zero_add, Nat.min_eq_left len]

theorem table_matches_all2 (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = 156920)
    (read : ∀ j < 6851, (packBytes p.data.toList).getD j 0 = (packBytes raw.data.toList).getD (layoutWord2 j) 0)
    (enough : 54808 ≤ p.size) :
    TabW (extractorInput c p L).toArray (fsQM msgs2 raw) chainCut2 compactTable2 := by
  refine ⟨compactTable2_length, fun i hi0 hiN => ⟨?_, fun hiN' d => ?_⟩⟩
  · rw [compactEntry_getD2 hiN (by norm_num), chainEntry2, ite_eq_right (by omega)]
    show (toWord (5 + (compactMsg2 i).1 / 8)).toNat < 2 ^ 62
    have hsm := compactMsg_small2 hi0 (scan_targets ▸ hiN)
    rw [toNat_toWord (by omega)]
    omega
  · have hiN'' : i < nCh2 := scan_limited hiN'
    have hsm := compactMsg_small2 hi0 hiN''.le
    obtain ⟨sz, lt, words⟩ := target_words2 c p raw L hsize enough hi0 hiN''
      (fun j hj => by
        have hnz : (msg2 i).2 ≠ 0 := by omega
        exact read _ (layoutWord2_local (msgKept2 hi0 hiN'') hnz hj).2.1) d
    have e0 := compactEntry_getD2 hiN (k := 0) (by norm_num)
    have e1 := compactEntry_getD2 hiN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, chainEntry2, ite_eq_right (by omega)]
    refine ⟨by rw [sz]; rfl, lt, fun j hj => ?_⟩
    rw [words j hj]
    show _ = if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5 + (compactMsg2 i).1 / 8)).toNat + (j - 4)) 0
    rw [toNat_toWord (by omega)]

theorem chain_recoveredEV (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hraw : raw.size = 156920) (enough : logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (size : chEnd ≤ s.M.size)
    (dense : ∀ j < 6851, rd s.M (denseBase + j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I (denseChain (posL p.size) chainCut2 compactTable2 sd6) s
    (∀ i < chainCut2, ∀ a,
      fmAns (fsQM msgs2 raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB + 4 * i + m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j < 6851, (packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord2 j) 0 := by
    intro j hj
    rw [virtualOf_word enough (by change j < 9553; omega), dense j hj]
  have big : 54808 ≤ v.size := by rw [sz]; exact le_trans (by decide) enough
  have table := table_matches_all2 c v raw L hraw read big
  have hV : (extractorInput c v L).length ≤ 2 ^ 64 := (tape_length_eq c p v L sz).trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have len : compactTable2.length ≤ 8192 := by
    rw [compactTable2_length]; decide
  have hN : chainCut2 < 2 ^ 11 := by decide
  rw [ShortFrontAligned.denseChain_exact _ _ s _ _ _ hN len model size]
  have eqPos : 5 + (v.size + 7) / 8 = posL p.size := by rw [sz]; rfl
  obtain ⟨-, hans, hheap⟩ := chainIR_sem c v L eqPos hq hV hN table (seedOK_sd6 _)
    (st₀ := zeroDL) (by rw [fsQM2_def, ite_eq_left rfl]; rfl) s inv size
  refine ⟨fun i hi a ha m hm => ?_, hheap⟩
  have hs : ∀ i d, 0 < i → stateIn (fsQM msgs2 raw i d) = some d :=
    fun i d hi => stateIn_fsQ2 raw hi d
  have hsc := scanC_answers (N := chainCut2) (st₀ := zeroDL) hs hSt hi
  rw [ha] at hsc
  have hlen := (scanC_fm (N := chainCut2) (st₀ := zeroDL) (L := L) (T := fsQM msgs2 raw) hs hSt).1
  have good : i < (scanC (fsQM msgs2 raw) chainCut2 zeroDL L).1 := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hsc).1
  have answer : (scanC (fsQM msgs2 raw) chainCut2 zeroDL L).2.2.getD i default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans i good m hm, answer]

private theorem noOut_layeredFrontEV (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR)
    (chain : FrontChain C) (cap : Nat → Nat) : hasOut (layeredFront pos R C cap) = false := by
  have hreads : hasOut (layeredReads pos cap) = false := by
    simp only [layeredReads, read6IR, hasOut, Bool.or_eq_false_iff,
      Multiproof.TruncatedMerkle.hasOut_projectedReadIR, and_self]
  have hidx : hasOut (idxIR4 bX6 pos) = false := rfl
  have hrst : hasOut resetDense = false := rfl
  simp only [layeredFront, hasOut, hidx, ok.noOut, hrst, chain.noOut, hreads, Bool.or_self]

section FrontAndDescent
attribute [local irreducible] semXIR

theorem front_compact_ev (c : Digest) (p front0 front raw : Proof) (L : Log)
    (size : isCompactSize2 p.size) (expanded : expandFrontW2 p = some front0)
    (filled : Filled2 front0 front) {op : List ByteArray} (restored : Multiproof.SmallCapsS2.Restored front raw op)
    (ck : fmAns (fsQM msgs2 raw) zeroDL L ckChain2 = some (ckOf2 p))
    (s : St) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6 + L.length + L.length ≤ s.M.size)
    (sel : rd s.M rIsSz ≠ 0)
    (hpos : rd s.M rPosL = toWord (posL p.size) ∧ rd s.M rPosL1 = toWord (posL p.size + 1)) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFront2 fallbackFront2) s
    Inv after.M ∧ after.o = s.o ∧ FrontReady2 after.M raw L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have exp2 : expandFront2 p = some front0 := (expandFrontW2_eq p).symm.trans expanded
  have high : p.size ≤ 284368 := by have h2 : p.size ≤ 132940 := size.2; omega
  have rsz : raw.size = 156920 := restored_size restored
  rw [semXIR_ite, ite_eq_right sel,
    semXIR_compactFront2_eq I s (posL p.size) inv hpos.1 hpos.2, compactFront2At]
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have space' : denseBase + denseWords ≤ indexed.M.size := by
    have z : indexed.M.size = s.M.size := size_sem I (idxIR4 bX6 (posL p.size)) s
    rw [z]
    change 33488896 + 9553 ≤ s.M.size
    change 2147483648 + L.length + L.length ≤ s.M.size at room
    omega
  obtain ⟨a, b⟩ := front_sem2 c p raw L s rsz high hq ht hlabels inv room
    recoverPacked2 packed_front2 (compactChain2At (posL p.size)) (compact_chain2At (posL p.size)).wf
    (fun j => fillHi2 ≤ 8 * j ∧ 8 * j + 8 ≤ tailLo2) (fun _ kept below => ⟨kept, below⟩)
    (fun j hj kept => ready c p front0 front raw L indexed size exp2 inv' space' filled restored j kept.1 kept.2 hj)
    (fun t ti ts tr dense => chain_from_checkpoint2At c p raw L t rsz size hq ht hSt ti ts tr
      (fun j kept below hj => dense j hj ⟨kept, below⟩) ck)
    compactCapBase2 bases_fit
    (fun i hi j hj => compactCapWords2 c p front0 front raw L size exp2 filled restored hi hj)
  exact ⟨a, sem_o _ _ _ (noOut_layeredFrontEV _ _ packed_front2 _ (compact_chain2At (posL p.size)) _), b⟩

theorem front_fallback_ev (c : Digest) (p : Proof) (L : Log)
    (size : p.size = answerFallbackBytes2)
    (s : St) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6 + L.length + L.length ≤ s.M.size)
    (sel : rd s.M rIsSz = 0) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFront2 fallbackFront2) s
    Inv after.M ∧ after.o = s.o ∧ FrontReady2 after.M (p.extract 0 rawBytes2) L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have low : logicalFront ≤ p.size := by rw [size]; decide
  have high : p.size ≤ 284368 := by rw [size]; decide
  have rsz : (p.extract 0 rawBytes2).size = 156920 := by
    rw [ByteArray.size_extract, size]; decide
  have program : fallbackChain2 = denseChain (posL p.size) chainCut2 compactTable2 sd6 := by
    rw [fallbackChain2_eq, size]
  have eF : fallbackFront2 = layeredFront (posL p.size) recoverFallback2 fallbackChain2 capW2 := by
    rw [fallbackFront2_eq, size]
  rw [semXIR_ite, ite_eq_left sel, eF]
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have space' : denseBase + denseWords ≤ indexed.M.size := by
    have z : indexed.M.size = s.M.size := size_sem I (idxIR4 bX6 (posL p.size)) s
    rw [z]
    change 33488896 + 9553 ≤ s.M.size
    change 2147483648 + L.length + L.length ≤ s.M.size at room
    omega
  obtain ⟨a, b⟩ := front_sem2 c p (p.extract 0 rawBytes2) L s rsz high hq ht hlabels inv room
    recoverFallback2 fallback_front2 fallbackChain2 fallback_chain2.wf
    (fun _ => True) (fun _ _ _ => trivial)
    (fun j hj _ => recoveredFallback_raw2 c p L indexed size inv' space' hj)
    (fun t ti ts tr dense => by
      rw [program]
      obtain ⟨answers, keeps⟩ := chain_recoveredEV c p (p.extract 0 rawBytes2) L t rsz low
        hq ht hSt ti ts tr (fun j hj => dense j hj trivial)
      exact ⟨fun i _ hi => answers i hi, keeps⟩)
    capW2 (fun i hi => by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide)
    (fun i hi j hj => fallbackCapWords2 c p L size hi hj)
  exact ⟨a, sem_o _ _ _ (noOut_layeredFrontEV _ _ fallback_front2 _ fallback_chain2 _), b⟩

theorem resume_ready_ev {Φ : PhasesF}
    (hF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (hw : Φ.whir = whirAt whirPPQ2)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {p raw : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hsz : raw.size = 156920)
    (good : Lvm6.ExtAll Whir.I6 SGood TGood P17 x h ∧ Lvm6.RG Whir.I6 GWDcPQ2 P17 h)
    (front : St) (fi : Inv front.M) (fo : front.o = #[]) (ready : FrontReady2 front.M raw L)
    (room : mem6 ≤ front.M.size) :
    let I := (extractorInput c p L).toArray
    let filled := semXIR I fillBld front
    let after := semXIR I descentBody2 filled
    DescendedEV after h := by
  let I := (extractorInput c p L).toArray
  obtain ⟨hInv, hOut, hSz, hFPQ, hn0⟩ := fillBld_of_frontReady hF hw ex hsz I front fi fo ready
    ((show 67108864 ≤ mem6 by decide).trans room)
  exact descend_from_filledEV good I _ hInv hOut hFPQ hn0 (by rw [hSz]; exact room)

private theorem sem_seq4_ev (I : Array Word) (s : St) (a b c d : XIR) :
    semXIR I (.seq a (.seq b (.seq c d))) s = semXIR I d (semXIR I c (semXIR I b (semXIR I a s))) := by
  simp only [semXIR_seq]

theorem sem_layered_selected2 (I : Array Word) (S : St) (D : XIR)
    (kind : rd (semXIR I (parseIR packedBytes2) S).M rIsK ≠ 0)
    (selected : rd (semXIR I evCheckFallbackSize2 (semXIR I (parseIR packedBytes2) S)).M rB0 ≠ 0) :
    semXIR I (layeredIR2 D) S = semXIR I layeredOut
      (semXIR I D (semXIR I fillBld (semXIR I (.ite rIsSz compactFront2 fallbackFront2)
        (semXIR I evCheckFallbackSize2 (semXIR I (parseIR packedBytes2) S))))) := by
  rw [layered_run_split2, ite_eq_right kind, ite_eq_right selected, layeredDec2_eq]
  exact sem_seq4_ev I _ _ _ _ _

end FrontAndDescent

end EVFallbackFront

#print axioms EVFallbackFront.layeredExt2_size
#print axioms EVFallbackFront.costLayered2
#print axioms EVFallbackFront.haltsLayered2
#print axioms EVFallbackFront.front_compact_ev
#print axioms EVFallbackFront.front_fallback_ev
#print axioms EVFallbackFront.resume_ready_ev
