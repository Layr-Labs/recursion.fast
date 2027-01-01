-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import Lvm6CertRead
import SmallCapsChildOut
import SmallCapsSignedChild
import SmallCapsWordMap

set_option autoImplicit false
set_option maxRecDepth 40000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Q
open Lvm.Replay Lvm6.Cert

def physicalLens := 856 :: blkLens physicalBlocks

theorem physicalLens_plan : signedPlan.map PE6.len = 7 :: physicalLens := by decide +kernel

theorem physicalLens_ok : physicalLens.all (fun n => decide (n % 8 = 0)) = true := traceLengthsAligned

private theorem alignedLaneSum (ls : List Nat)
    (ha : ls.all (fun n => decide (n % 8 = 0)) = true) :
    (ls.map fun n => 40 + n).sum = 8 * lanesOf ls := by
  unfold lanesOf
  induction ls with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [List.map_cons, List.sum_cons, ih ha.2]
    omega

theorem physicalLens_size : 6 + lanesOf physicalLens = 51497 := by
  have h : 1 + ((signedPlan.map PE6.len).map fun n => 40 + n).sum = 411976 := by
    simpa only [hashedLen6, List.map_map, Function.comp_def] using signedGeometry
  rw [physicalLens_plan, List.map_cons, List.sum_cons, alignedLaneSum _ physicalLens_ok] at h
  omega

/-- `kfix_lanes_le`: a lane-count bound from a proved lane count, over a variable list (so the kernel does not
evaluate the concrete lane sum to compare `Nat` literals). -/
theorem kfix_lanes_le (l : List ℕ) (n : ℕ) (h : 6 + lanesOf l = 51497) (hn : 51497 ≤ n) :
    6 + (l.map fun len => 5 + len / 8).sum ≤ n := by
  rw [← lanesOf, h]; exact hn

theorem physicalStackTrace (q : Stack) :
    Lvm6.Node.Asm.trOfS q = readTrace6 physicalLens (Ws q) := by
  rw [Lvm6.Node.Asm.trOfS, physicalPlan_eq, wsS_eq]
  apply decode6_readTrace _ physicalLens_plan
    (fun n h => of_decide_eq_true (List.all_eq_true.mp physicalLens_ok n h))
  exact kfix_lanes_le physicalLens nL physicalLens_size (by decide)

theorem canonicalStackTrace (q : Stack) :
    semanticTrace (Lvm6.Node.Asm.wsS q) = readTrace6 lensD (fun j => Ws q (physicalWord j)) := by
  let ws := Lvm6.Node.Asm.wsS q
  have hLen : ws.length = 2^16 := by simp [ws, wsS_eq, nL]
  have hP : hashedLen6 signedPlan ≤ 8*ws.length := by rw [signedGeometry, hLen]; decide
  have hR : hashedLen6 planP17 ≤ 8*ws.length := by rw [hLen]; decide +kernel
  rw [← canonicalWords_decode _ hP hR]
  have eq : canonicalWords ws = (List.range nL).map (fun j => Ws q (physicalWord j)) := by
    unfold canonicalWords
    rw [hLen]
    apply List.map_congr_left
    intro j hj
    rw [show ws = (List.range nL).map (Ws q) by exact wsS_eq q]
    have fit := physicalWord_bounds (by decide : 51497 ≤ nL) (List.mem_range.mp hj)
    simp only [getD_toArray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range fit, Option.map_some,
      Option.getD_some]
  change decode6 planP17 (canonicalWords ws) = _
  rw [eq]
  apply decode6_readTrace _
    (by rw [← planOf_P17_eq]; exact planOf_P_lens)
    (fun n h => (lensOK n h).1)
  exact kfix_lanes_le lensD nL lanesD (by decide)

end Multiproof.SmallCaps
