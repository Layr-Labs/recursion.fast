import T24B
import G3RPlan

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.V.T24B

open RecursionFast Lvm Lvm.FS Lvm.T Lvm6.CompactB
open LeanVM.Parameters

theorem queries_VSBcompact24 (Ti : Ty.TInst6) (P : PT) (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBcompact24 Ti P vk c π).queries H).length ≤ qVlvm := by
  unfold VSBcompact24 VB.bOneB VSBcompactRaw24
  generalize (FBcB24 (iBfast24 Ti) P.eval8 (tyFfastB24 Ti) (pwSdep24 Ti)) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        try dsimp only
        rw [CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes pzBC, 0⟩, #[]⟩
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

theorem queries_VScU3T24 (Ti : Ty.TInst6) (P : PT) (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScU3T24 Ti P vk c π).queries H).length ≤ qVlvm := by
  unfold VScU3T24
  split
  · exact queries_VSBcompact24 Ti P H vk c π
  · exact T24N.nativeQueries24 Ti P vk c π H

end Lvm6.V.T24B
