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

theorem physicalLens_ok : physicalLens.all (fun n => decide (n % 8 = 0)) = true := by decide +kernel

theorem physicalLens_size : 6 + lanesOf physicalLens = 60048 := by decide +kernel

theorem physicalStackTrace (q : Stack) :
    Lvm6.Node.Asm.trOfS q = readTrace6 physicalLens (Ws q) := by
  rw [Lvm6.Node.Asm.trOfS, physicalPlan_eq, wsS_eq]
  apply decode6_readTrace _ physicalLens_plan
    (fun n h => of_decide_eq_true (List.all_eq_true.mp physicalLens_ok n h))
  change 6 + lanesOf physicalLens ≤ _
  rw [physicalLens_size]
  decide

theorem canonicalStackTrace (q : Stack) :
    semanticTrace (Lvm6.Node.Asm.wsS q) = readTrace6 lensD (fun j => Ws q (physicalWord j)) := by
  let ws := Lvm6.Node.Asm.wsS q
  have hLen : ws.length = 2^18 := by simp [ws, wsS_eq, nL]
  have hP : hashedLen6 signedPlan ≤ 8*ws.length := by rw [signedGeometry, hLen]; decide
  have hR : hashedLen6 planP17 ≤ 8*ws.length := by rw [hLen]; decide +kernel
  rw [← canonicalWords_decode _ hP hR]
  have eq : canonicalWords ws = (List.range nL).map (fun j => Ws q (physicalWord j)) := by
    unfold canonicalWords
    rw [hLen]
    apply List.map_congr_left
    intro j hj
    rw [show ws = (List.range nL).map (Ws q) by exact wsS_eq q]
    have fit := physicalWord_bounds (by decide : 60048 ≤ nL) (List.mem_range.mp hj)
    simp only [getD_toArray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range fit, Option.map_some,
      Option.getD_some]
  change decode6 planP17 (canonicalWords ws) = _
  rw [eq]
  apply decode6_readTrace _
    (by rw [← planOf_P17_eq]; exact planOf_P_lens)
    (fun n h => (lensOK n h).1)
  change 6 + lanesOf lensD ≤ _
  rw [lanesD]
  decide

end Multiproof.SmallCaps
