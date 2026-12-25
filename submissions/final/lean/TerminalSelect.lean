import TerminalNodeWeight
import TerminalTreeWeight

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo restrictHalf)
attribute [local irreducible] layLeaf4 layPure4
variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results}

theorem stack_ma (rep : Matches M t o r) (y : Hdr4) :
    ∀ c ∈ r.stackClaims M y, c.Multiaffine 22 := by
  intro c hc
  simp only [Results.stackClaims,claims,List.mem_append,List.mem_map] at hc
  rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
  · simp only [commitClaims,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact multiaffine_eqPt22 _ (by simp [draws]) _
  · exact extend_multiaffine 21 true d (treeCols4_multiaffine y.h r.tree rep.treeShape.1 d hd)
  · apply extend_multiaffine
    rcases hd with h | h
    · exact spClaims4_multiaffine rep.spongeShape rep.linkShape.2.1 d h
    · simp only [ty2Claims4At,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact reg2Claim4_multiaffine layLeaf4 layPure4 true _ r.typed.ry _

theorem batch_ma (rep : Matches M t o r) (y : Hdr4) {rp : RingPhC} {cl : StackClaim6}
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl) :
    cl.Multiaffine 22 := by
  rw [ring.1]
  exact (Lvm6.multiaffine_iff_mle 22 _).mpr
    (claimOf6_mle 22 _ _ _ (ring_shape rep y).2.2.1 rfl
      fun d hd => (Lvm6.multiaffine_iff_mle 22 d).mp (stack_ma rep y d hd))

theorem restrict_ok (b : Bool) {c : Ctx} {x : List C2} (hx : x.length = 22)
    {gate : Cell} {s : C2} (g : gate.val M = 1)
    (hs : ev2 M s = eqPt [Unified.bit b] ((x.map (ev2 M)).drop 21))
    {gs : List (List C2 → Cell → BM (List C2))} {cs : List (List Lvm6.Ring.Claim)}
    (rep : List.Forall₂ (fun G ds => ClaimsAtN 21 (fun M' => M' = M) ds G) gs cs) :
    HsA c M (restrictHalf s gs x gate) fun ws =>
      ws.map (ev2 M) = (cs.flatten.map (extendClaim 21 b)).map fun d => d.1 (x.map (ev2 M)) := by
  unfold restrictHalf
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz =>
    hsA_bind (hsA_mapClaimsMulti (M := M) (n := 21) (Pre := fun M' => M' = M) rfl (x.take 21) (by simp [hx]) g rep) fun vals hv =>
    hsA_of_hs (hs_mono (hs2_mapB _ (fun w => ev2 M w * ev2 M s) _
      (fun w _ => hs_mono (hs2_mul w s z) fun a ha => by rw [ha,Lvm6.QC.ev2_of_zero hz,add_zero]))
        fun ws hw => ?_)
  have he := congrArg (List.map (fun v => v * ev2 M s)) hv
  simp only [List.map_map,Function.comp_def,List.map_take] at he
  rw [hw,he,hs,List.map_map]
  rfl

theorem selector {z : C2} {x : List C2} (hz : ev2 M z = 0) (hx : x.length = 22) :
    ev2 M (x.getD 21 z) = eqPt [Unified.bit true] ((x.map (ev2 M)).drop 21) ∧
    1 + ev2 M (x.getD 21 z) = eqPt [Unified.bit false] ((x.map (ev2 M)).drop 21) := by
  have n : (x.map (ev2 M)).length = 22 := by simp [hx]
  rw [Lvm6.QC.ev2_getD hz,List.drop_eq_getElem_cons (by omega : 21 < (x.map (ev2 M)).length),
    List.drop_eq_nil_of_le (by omega : (x.map (ev2 M)).length ≤ 21+1),
    List.getD_eq_getElem _ _ (by omega)]
  simp [eqPt,Unified.bit,CharTwo.add_self_eq_zero]

end Packed674.Unified.Terminal
