import Subfield32NTT
import UnifiedMachine
import JointXCost
section ScopeUnifiedBudget
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
open Lvm6.FD Lvm.Nb Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open Packed674.JointInner.View (limit limit_ok)
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
open Lvm6.Subfield32.Static
open Packed674.JointInner.View.StoreCost
private def frontCost := (info (idxIR4 logBase logWord)).join
  ((chain logWord 1182 sd6).join (info
    (.seq (read4IR logBase logWord 124 rows 22 1552)
      (.seq (read4IR logBase logWord 8629 (wB4 1) 20 512) fill))))
private theorem frontCost_eq : info front = frontCost :=
  front_eq _ _ logWord 1182 message sd6
private def decoderCost := frontCost.join (info
  (.seq descent output))
private theorem decoderCost_eq : info decoder = decoderCost := by
  rw [decoder, Packed674.JointInner.View.StoreCost.seq, frontCost_eq]
  rfl
private theorem decoder_checks :
    (sizeIR decoder = 125742 ∧ sizeIR front = 49682 ∧
      sizeIR descent = 62604 ∧ sizeIR output = 13454) ∧
    ((limit decoder).valid = true ∧ (limit decoder).fixed = 242148429141830 ∧
      (limit decoder).slope ≤ 2548) ∧
    (wellFormed decoder = true ∧ fixed descent = true ∧ fixed output = true) ∧
    (hasOutF front = false ∧ hasOutF descent = false ∧ outs output 0 = 524290) := by
  rw [show wellFormed decoder = decoderCost.wf from congrArg Info.wf decoderCost_eq,
      show hasOutF front = frontCost.emits from congrArg Info.emits frontCost_eq,
      show sizeIR decoder = decoderCost.size from congrArg Info.size decoderCost_eq,
      show sizeIR front = frontCost.size from congrArg Info.size frontCost_eq,
      show limit decoder = decoderCost.bound from congrArg Info.bound decoderCost_eq]
  decide +kernel
theorem size : sizeIR decoder = 125742 ∧ sizeIR front = 49682 ∧
    sizeIR descent = 62604 ∧ sizeIR output = 13454 := decoder_checks.1
theorem affine : (limit decoder).valid = true ∧
    (limit decoder).fixed = 242148429141830 ∧ (limit decoder).slope ≤ 2548 :=
  decoder_checks.2.1
theorem structural : WF decoder ∧ NoLoopT descent ∧ NoLoopT output := by
  rw [← wellFormed_iff, ← fixed_iff, ← fixed_iff]
  exact decoder_checks.2.2.1
private theorem fixed_out (p : XIR) (t : Nat) (h : NoLoopT p) : outs p t = outs p 0 := by
  induction p <;> simp_all [outs, NoLoopT]
theorem output_bound (t : Nat) : outs decoder t = 524290 ∧ outs decoder t ≤ outCap := by
  have h : hasOutF front = false ∧ hasOutF descent = false ∧ outs output 0 = 524290 := by
    exact decoder_checks.2.2.2
  simp only [decoder, outs, outs_zero front t h.1, outs_zero descent t h.2.1,
    fixed_out output t structural.2.2, h.2.2]
  decide
end Packed674.Unified.Machine
end ScopeUnifiedBudget
section ScopeUnifiedGuard
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def checkLength : XIR :=
  .seq (readAt 80 4) (.blk [.const 81 (toWord 166408), .op .eq 80 80 81])
theorem check_wf : WF checkLength := by simp +decide [checkLength,readAt,WF,rA]
theorem check_sem (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (hπ : π.size < 2^64) :
    rd (semXIR (extractorInput c π L).toArray checkLength s).M 80 ≠ 0 ↔ π.size = 166408 := by
  have hm := hs.1
  simp only [regs] at hm
  have ht : toWord π.size = toWord 166408 ↔ π.size = 166408 := by
    constructor
    · intro h
      simpa only [toNat_toWord hπ, toNat_toWord (by decide : 166408 < 2^64)] using congrArg BitVec.toNat h
    · intro h; rw [h]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
    [checkLength,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,
     BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,XOp.eval,getD_toArray,tape_getD4,ht]
  split <;> simp_all
private theorem tape_pL_le_div5 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ((extractorInput c π L).toArray.getD pL 0).toNat ≤ (extractorInput c π L).length / 5 := by
  have hlog : 5 * L.length ≤ (extractorInput c π L).length := by
    have := length_logEntries L
    rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
  have hlen : (extractorInput c π L).toArray.getD pL 0 = toWord L.length := by
    rw [← hs, getD_toArray, tape_eq, logWords]
    have hpre : 5 + (π.size + 7) / 8 = ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList).length := by
      simp [packBytes_length, Array.length_toList, ByteArray.size_data]; omega
    rw [hpre]
    exact getD_append_length _ _ _
  rw [hlen, toNat_toWord (by omega)]; omega
theorem front_safe (c : Digest) (π : Proof) (L : Log) (hs : π.size = 166408)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length front :=
  .seq (safe_idxIR4 (bX := logBase) (pL := logWord) (by decide) (tape_pL_le_div5 c π L (hs_posL hs) ht))
    (.seq (safe_chainIR c π L (hs_posL hs) hq ht 1182 (tab4 message 1182)
        (by simp [sd6, NoLoopT]) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
      (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
        (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
          (.seq (safe_of_noLoopT (noLoopT_cpsIR _))
            (.seq (safe_of_noLoopT (noLoopT_tcpMemIR ..)) (safe_of_noLoopT (noLoopT_tcpMemIR ..)))))))
end Packed674.Unified.Machine
end ScopeUnifiedGuard
