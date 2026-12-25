import UnifiedMachine
import UnifiedBridge
import JointXSelector

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open Packed674.JointInner.View (request tape_prefix)
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem on_tape (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (h : Header) (read : parse π = some h) :
    rd (semXIR (extractorInput c π L).toArray selectA s).M 80 ≠ 0 ↔ c = h.A := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bad
  cases Option.some.inj read
  have sz : 8 + 32 ≤ π.size := by omega
  have req : request (extractorInput c π L).toArray = packBytes c.toList := by
    change (List.range 4).map (fun i => (extractorInput c π L).toArray.getD i 0) = _
    refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,getD_toArray,tape_prefix _ _ _ _ (by
      rw [packBytes_digest_length] at hj; exact hj),List.getD_eq_getElem _ _ hj]
  have digest : rdD (π.data.toList.take π.size) 8 = readDigestAt π 8 := by
    apply Vector.ext
    intro i hi
    simp only [rdD,FS.dg,readDigestAt,Vector.getElem_ofFn,getD_drop']
    rw [getD_take' _ (by omega)]
    simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
  have pair : (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (6+i) 0) =
      packBytes (readDigestAt π 8).toList := by
    refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
    intro i hi hj
    have d := tape_digest (c := c) (π := π) (L := L) (o := 8) (by decide) sz le_rfl
      (i := i) (by simp at hi; exact hi)
    rw [digest,List.getD_eq_getElem _ _ hj] at d
    rw [List.getElem_map,List.getElem_range]
    exact d
  rw [select_sem _ _ hs.1]
  change request (extractorInput c π L).toArray = (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (6+i) 0)
    ↔ c = readDigestAt π 8
  rw [req,pair]
  exact ⟨packBytes_digest_inj,fun e => e ▸ rfl⟩

end Packed674.Unified.Machine
