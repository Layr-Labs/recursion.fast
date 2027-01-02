import Child76Segments
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open private Lvm6.Inner4Ary.Node.afterV_treeProg18_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens from Lvm6Inner4Node
noncomputable def tailHigh (r : Results) (M : Mem) (y : Hdr4) :=
  finishHigh (slices (r.high y) r.low) (r.stackClaims M y)
attribute [local irreducible] layLeaf4 layPure4 geo shape76 active plan Auth.openings finishHigh
theorem phases {M : Mem} {h : Header} {t : TreeOutC} {o : PureOutE}
    {vs : List V.Val} (seg : Segments M vs) (red : Reduced M (nodeHeader h) t o) :
    ∃ r : Results, Matches M t o r ∧
      (afterV (tailHigh r M (treeHeader h)) (seg.ring ++ seg.opening) = some (.ret true) →
        V.replay (programHigh (nodeHeader h) (treeHeader h)) vs = true) := by
  have hc := commit_after 97 _ seg.cap.pow seg.cap.scalar seg.cap.events
  obtain ⟨tr,ht,rt⟩ := afterV_of_runs red.tree seg.treeMatch.pow seg.treeMatch.scalar seg.treeMatch.events
  obtain ⟨sp,hs,rs⟩ := afterV_of_runs red.sponge seg.spMatch.pow seg.spMatch.scalar seg.spMatch.events
  obtain ⟨lk,hl,rl⟩ := afterV_of_runs red.link seg.lkMatch.pow seg.lkMatch.scalar seg.lkMatch.events
  obtain ⟨ty,hy,ry⟩ := afterV_of_runs red.typed seg.tyMatch.pow seg.tyMatch.scalar seg.tyMatch.events
  let r : Results := ⟨tr,sp,lk,ty⟩
  refine ⟨r,⟨rt,Lvm6.Inner4Ary.Node.afterV_treeProg18_lens _ _ ht,
    rs,Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens _ _ hs,
    rl,Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens true _ _ hl,
    ry,Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens _ _ _ _ _ _ _ _ _ _ hy⟩,?_⟩
  intro hend
  have tv : afterV (tree4Leaf (treeHeader h)) seg.tree = some (.ret (r.high (treeHeader h))) := by
    unfold tree4Leaf
    rw [← List.append_nil seg.tree,afterV_bind_append _ ht]; rfl
  have sv : afterV (sponge4Pure true (nodeHeader h)) (seg.sponge ++ seg.link) =
      some (.ret r.low) := by
    unfold sponge4Pure spongePhaseInner4
    rw [← List.append_nil seg.link,bind_assoc,afterV_bind_append _ hs,bind_assoc,afterV_bind_append _ hl]
    rfl
  have yv : afterV (typed4Pure true (nodeHeader h)) seg.typed =
      some (.ret (ty2Claims4At layLeaf4 layPure4 true ty)) := by
    have len : (nodeHeader h).accIn.1.length = phiVarsBoth := by simp [nodeHeader,phiVarsBoth]
    have req : afterV (VerifierProgram.require ((nodeHeader h).accIn.1.length = phiVarsBoth)) [] =
        some (.ret ()) := by unfold VerifierProgram.require; rw [ite_eq_left len]; rfl
    unfold typed4Pure typed4PureAt
    rw [show seg.typed = [] ++ (seg.typed ++ []) by simp,afterV_bind_append _ req,afterV_bind_append _ hy]
    rfl
  apply Lvm6.Node.replay_of_afterV
  rw [seg.eq,programHigh,afterV_bind_append _ hc,reductionsHigh,afterV_bind_append _ tv,
    afterV_bind_append _ sv,afterV_bind_append _ yv]
  exact hend
end Trial.Entry.Child76.Refine
